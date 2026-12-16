import Proofs.KzgComputeCells.X86Close
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.Fft (Canonical)
def codeFor (s : Cpu) := BlobToPoly.status (fields (inputBlob s))

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size : Nat}

def Decoded (c : Invocation profile base s size) (u : Cpu) : Prop :=
  ∃ a b, ∃ (h : AtCall c a) (args : ParseArgs base s a size),
    Intact c a ∧ Crypto.Kzg.BlobToPoly.X86_64.Result (parser h args) b ∧
    b.regs.get .rax = 0 ∧ Preserved c b u

def Transformed (c : Invocation profile base s size) (u : Cpu) : Prop :=
  ∃ a b, Decoded c a ∧ AtCall c a ∧ CoeffArgs base s a size ∧
    Crypto.Kzg.EvalToCoeff.X86_64.Result profile.coeff (coeffBase base) a b ∧ Preserved c b u

structure ParsePoint (c : Invocation profile base s size) (v : Cpu) : Prop where
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 62#64
  dest : v.regs.get .r12 = (buffers s size).output.base
  poly : v.regs.get .r13 = (buffers s size).poly.base
  same : OutputSame c v

structure CoeffPoint (c : Invocation profile base s size) (v : Cpu) : Prop where
  call : AtCall c v
  args : CoeffArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 84#64
  dest : v.regs.get .r12 = (buffers s size).output.base
  poly : v.regs.get .r13 = (buffers s size).poly.base
  roots : v.regs.get .r14 = (buffers s size).inverseRoots.base
  source : Decoded c v

structure ExtendPoint (c : Invocation profile base s size) (v : Cpu) : Prop where
  call : AtCall c v
  args : ExtendArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 105#64
  source : Transformed c v

structure Decision (c : Invocation profile base s size) (v : Cpu) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.rip = base + (if codeFor s = 0 then 66#64 else 105#64)
  status : v.regs.get .rax = codeFor s
  dest : v.regs.get .r12 = (buffers s size).output.base
  poly : v.regs.get .r13 = (buffers s size).poly.base
  accepted : codeFor s = 0 → Decoded c v

variable {c : Invocation profile base s size} {d : Invocation profile base t size}

theorem Decoded.keep (first : Decoded c u) (same : Preserved c u v) : Decoded c v := by
  obtain ⟨a,b,h,args,inv,run,ok,kept⟩ := first
  exact ⟨a,b,h,args,inv,run,ok,kept.trans same⟩

theorem CoeffPoint.canonical (p : CoeffPoint c u) : Canonical (Crypto.Kzg.EvalToCoeff.X86_64.poly u) (Crypto.X86_64.byteView u.mem) 4096 := by
  obtain ⟨_,_,h,args,_,run,ok,kept⟩ := p.source
  exact parsed_data (h := h) (args := args) run ok kept p.args

theorem ExtendPoint.canonical (p : ExtendPoint c u) : Canonical (Crypto.Kzg.ExtendedCells.X86_64.coeff u) (Crypto.X86_64.byteView u.mem) 4096 := by
  obtain ⟨_,_,_,h,args,run,kept⟩ := p.source
  exact transformed_data h args run kept p.args

theorem ExtendPoint.value (p : ExtendPoint c u)
    (run : Crypto.Kzg.ExtendedCells.X86_64.Result profile.extend (extendBase base) u v) : Value c v := by
  obtain ⟨_,_,first,_,args,transform,middle⟩ := p.source
  obtain ⟨_,_,h,fromBlob,inv,parse,ok,kept⟩ := first
  have result := assembly_value (h := h) (args := fromBlob) inv parse ok kept args transform middle p.args run
  refine ⟨?_,fun bad => False.elim (bad run.status)⟩
  rw [answer,if_pos run.status]
  exact result

theorem Decision.failed (p : Decision c u) (bad : codeFor s ≠ 0) : Restoring c u 105 := by
  have status : codeFor s = 10 := by
    have possible (xs : List (Vector UInt8 32)) :
        BlobToPoly.status xs ≠ 0 → BlobToPoly.status xs = 10 := by
      unfold BlobToPoly.status
      split <;> simp
    exact possible _ bad
  refine ⟨p.idle.toIntact,p.resume,?_,.inl rfl,?_,fun _ => p.same⟩
  · rw [p.site,if_neg bad]
  · rw [answer,p.status,if_neg bad,status]
    exact rejected p.fit bad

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

theorem Public.extend (same : Public s t size) (a : ExtendPoint c u) (b : ExtendPoint d v) :
    Crypto.Kzg.ExtendedCells.X86_64.PublicCall (extendCallAt a.call a.args a.canonical) (extendCallAt b.call b.args b.canonical) :=
  ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
    a.args.poly.trans ((congrArg (·.poly.base) same.areas).trans b.args.poly.symm),
    a.args.values.trans ((congrArg (·.values.base) same.areas).trans b.args.values.symm),
    a.args.forwardRoots.trans ((congrArg (·.forwardRoots.base) same.areas).trans b.args.forwardRoots.symm),
    a.args.output.trans ((congrArg (·.output.base) same.areas).trans b.args.output.symm),
    a.link.trans b.link.symm⟩

#print axioms Public.parse
#print axioms ExtendPoint.value

end Crypto.Kzg.ComputeCells.X86_64
