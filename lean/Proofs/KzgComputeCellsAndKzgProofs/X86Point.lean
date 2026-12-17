import Proofs.KzgComputeCellsAndKzgProofs.X86Close
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.Fft (Canonical)
open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.ComputeCells.X86_64 (input_eq read_polynomial)
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open EthLib.Cryptography.Kzg (TrustedSetup polynomialEvalToCoeff blobToPolynomial)
open Crypto.Kzg.BatchInverse (words)
variable {st otherSetup : TrustedSetup}

def codeFor (s : Cpu) := BlobToPoly.status (fields (blob s))

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size : Nat}

def Decoded (c : Invocation rom profile base s size) (u : Cpu) : Prop :=
  ∃ a b, ∃ (h : AtCall c a) (args : ParseArgs base s a size),
    Intact c a ∧ Crypto.Kzg.BlobToPoly.X86_64.Result (parser h args) b ∧
    b.regs.get .rax = 0 ∧ Preserved c b u

def Transformed (c : Invocation rom profile base s size) (u : Cpu) : Prop :=
  ∃ a b, Decoded c a ∧ AtCall c a ∧ CoeffArgs base s a size ∧
    Crypto.Kzg.EvalToCoeff.X86_64.Result profile.coeff (coeffBase base) a b ∧ Preserved c b u

structure ParsePoint (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 75#64
  setup : v.regs.get .rbx = (buffers s size).setup.base
  dest : v.regs.get .r13 = (buffers s size).output.base
  proofs : v.regs.get .r14 = (buffers s size).out.base
  poly : v.regs.get .r15 = (buffers s size).poly.base
  same : OutputSame c v

structure CoeffPoint (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  call : AtCall c v
  args : CoeffArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 94#64
  setup : v.regs.get .rbx = (buffers s size).setup.base
  dest : v.regs.get .r13 = (buffers s size).output.base
  proofs : v.regs.get .r14 = (buffers s size).out.base
  poly : v.regs.get .r15 = (buffers s size).poly.base
  source : Decoded c v

structure Fk20Point (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  call : AtCall c v
  args : Fk20Args base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 118#64
  source : Transformed c v

structure Decision (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.rip = base + (if codeFor s = 0 then 79#64 else 123#64)
  status : v.regs.get .rax = codeFor s
  setup : v.regs.get .rbx = (buffers s size).setup.base
  dest : v.regs.get .r13 = (buffers s size).output.base
  proofs : v.regs.get .r14 = (buffers s size).out.base
  poly : v.regs.get .r15 = (buffers s size).poly.base
  accepted : codeFor s = 0 → Decoded c v

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

theorem Decoded.keep (first : Decoded c u) (same : Preserved c u v) : Decoded c v := by
  obtain ⟨a,b,h,args,inv,run,ok,kept⟩ := first
  exact ⟨a,b,h,args,inv,run,ok,kept.trans same⟩

theorem CoeffPoint.canonical (p : CoeffPoint c u) : Canonical (Crypto.Kzg.EvalToCoeff.X86_64.poly u) (Crypto.X86_64.byteView u.mem) 4096 := by
  obtain ⟨_,_,h,args,_,run,ok,kept⟩ := p.source
  exact parsed_data (h := h) (args := args) run ok kept p.args

theorem Fk20Point.canonical (p : Fk20Point c u) : Canonical (buffers s size).poly (Crypto.X86_64.byteView u.mem) 4096 := by
  obtain ⟨_,_,_,h,args,run,kept⟩ := p.source
  exact transformed_data h args run kept

def Fk20Point.gate (p : Fk20Point c u) (lib : Library c st) : Gate c st u :=
  ⟨lib,p.call,p.args,p.intact,p.canonical⟩

theorem Fk20Point.value {z : Cpu} (p : Fk20Point c u)
    (run : (buffers s size).fk.Result st (Crypto.X86_64.byteView u.mem) (Crypto.X86_64.byteView z.mem))
    (same : Preserved c z v) (zero : v.regs.get .rax = 0) : Value st c v := by
  obtain ⟨_,_,first,_,args,transform,middle⟩ := p.source
  obtain ⟨_,_,h,fromBlob,inv,parse,ok,kept⟩ := first
  have result := assembly_value (h := h) (args := fromBlob) inv parse ok kept args transform middle run
  refine ⟨?_,fun bad => False.elim (bad zero)⟩
  rw [answer,zero,if_pos rfl,same.cells,same.proofs p.call.fit]
  exact result

theorem Fk20Point.polynomial (p : Fk20Point c u) :
    ∃ xs, blobToPolynomial (blob s) = .ok xs ∧
      words (buffers s size).poly (Crypto.X86_64.byteView u.mem) 0 4096 = (polynomialEvalToCoeff xs).toList.map encodeValue := by
  obtain ⟨_,_,first,_,args,transform,middle⟩ := p.source
  obtain ⟨_,_,h,fromBlob,inv,parse,ok,kept⟩ := first
  have parsed := (read_polynomial (c := parser h fromBlob) rfl parse ok).2
  rw [← inv.blob fromBlob]
  refine ⟨_,parsed,?_⟩
  rw [(middle.polynomial h.fit).1,← args.poly_area,transform.value.coefficients,
    args.poly_area,(kept.polynomial h.fit).1,← fromBlob.data]
  rfl

theorem Decision.failed (p : Decision c u) (bad : codeFor s ≠ 0) : Restoring st c u 123 := by
  have status : codeFor s = 10 := by
    have possible (xs : List (Vector UInt8 32)) :
        BlobToPoly.status xs ≠ 0 → BlobToPoly.status xs = 10 := by
      unfold BlobToPoly.status
      split <;> simp
    exact possible _ bad
  refine ⟨p.idle.toIntact,p.resume,?_,.inl rfl,?_,fun _ => p.same⟩
  · rw [p.site,if_neg bad]
  · rw [answer,p.status,if_neg bad,status]
    exact rejected st p.fit bad

theorem Public.code (same : Public s t size) : codeFor s = codeFor t := by
  rw [codeFor,codeFor,same.blob]

theorem Public.parse (same : Public s t size) (a : ParsePoint c u) (b : ParsePoint d v) :
    Crypto.Kzg.BlobToPoly.X86_64.SamePublic (parser a.call a.args) (parser b.call b.args) := by
  have blob := (a.intact.blob a.args).trans (same.blob.trans (b.intact.blob b.args).symm)
  refine ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
    a.args.poly.trans ((congrArg (·.poly.base) same.areas).trans b.args.poly.symm),
    a.args.input.trans ((congrArg (·.input.base) same.areas).trans b.args.input.symm),
    a.args.count.trans b.args.count.symm,rfl,a.link.trans b.link.symm,?_⟩
  exact (input_eq (c := parser a.call a.args) rfl).trans
    ((congrArg fields blob).trans (input_eq (c := parser b.call b.args) rfl).symm)

theorem Public.coeff (same : Public s t size) (a : CoeffPoint c u) (b : CoeffPoint d v) :
    Crypto.Kzg.EvalToCoeff.X86_64.PublicCall (coeffCallAt a.call a.args a.canonical) (coeffCallAt b.call b.args b.canonical) :=
  ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
    a.args.inverseRoots.trans ((congrArg (·.inverseRoots.base) same.areas).trans b.args.inverseRoots.symm),
    a.args.poly.trans ((congrArg (·.poly.base) same.areas).trans b.args.poly.symm),
    a.link.trans b.link.symm⟩


theorem Public.fk20 (same : Public s t size) (a : Fk20Point c u) (b : Fk20Point d v)
    (left : Library c st) (right : Library d otherSetup)
    (world : left.world a.call.fit = right.world b.call.fit)
    (image : retained c = retained d) :
    Crypto.Kzg.Fk20.X86_64.SameCaller (a.gate left).call (b.gate right).call := by
  refine ⟨world,image,?_⟩
  change (Fft.values (buffers s size).poly (Crypto.X86_64.byteView u.mem) 4096) = Fft.values (buffers t size).poly (Crypto.X86_64.byteView v.mem) 4096
  apply Vector.toArray_inj.mp
  obtain ⟨xs,parse,first⟩ := a.polynomial
  obtain ⟨ys,other,second⟩ := b.polynomial
  rw [same.blob,other] at parse
  cases parse
  rw [← BlobToKzgCommitment.values_array,← BlobToKzgCommitment.values_array,first,second]

#print axioms Public.fk20
#print axioms Fk20Point.value

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
