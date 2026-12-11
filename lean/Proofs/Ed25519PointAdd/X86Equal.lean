import Proofs.Ed25519PointAdd.X86Paired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PointAdd.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Environment Event ReportedAccess platformState savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def Executable (bytes : List (Array UInt8)) (base : Val) (auth : Authority) : Prop :=
  ∀ i < byteLength bytes, canonical (base + BitVec.ofNat 64 i) = true ∧
    auth.executable (base + BitVec.ofNat 64 i)

structure Call (base : Val) where
  cpu : Cpu
  auth : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  code : loaded instructions base cpu
  wrapperCode : Executable instructions base auth
  child : ∀ op, loaded (childBytes op) (childBase base op) cpu
  childCode : ∀ op, Executable (childBytes op) (childBase base op) auth
  wrapperFits : (wrapperRegion base).Valid
  codeAligned : base.toNat % 8 = 0
  childFits : ∀ op, (childRegion base op).Valid
  inputFits : (inputRegion cpu).Valid
  rightFits : (rightRegion cpu).Valid
  coefficientFits : (coefficientRegion base).Valid
  outputFits : (outputRegion cpu).Valid
  returnFits : (returnRegion cpu).Valid
  stackFits : 712 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  rightAligned : (rightRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  returnPC : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  addresses : ∀ p, (borrow base cpu).protected p → canonical p = true
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬shared base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬shared base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackRead : ∀ p, (stackRegion cpu).Contains p → auth.readable p
  stackWrite : ∀ p, (stackRegion cpu).Contains p → auth.writable p
  returnRead : ∀ p, (returnRegion cpu).Contains p → auth.readable p
  inputRead : ∀ p, (inputRegion cpu).Contains p → auth.readable p
  rightRead : ∀ p, (rightRegion cpu).Contains p → auth.readable p
  coefficientRead : ∀ p, (coefficientRegion base).Contains p → auth.readable p
  outputWrite : ∀ p, (outputRegion cpu).Contains p → auth.writable p
  inputValid : WellFormed (pointAt cpu (inputRegion cpu).base)

  rightValid : WellFormed (pointAt cpu (rightRegion cpu).base)
  coefficientLoaded : ∀ i : Fin 32,
    UInt8.ofBitVec (cpu.mem.read ((coefficientRegion base).base + BitVec.ofNat 64 i.val)) = coefficientBytes[i.val]!

def textFootprint (base : Val) (p : Val) : Prop :=
  (wrapperRegion base).Contains p ∨ ∃ op, (childRegion base op).Contains p

def Call.borrowed {base : Val} (c : Call base) : Authority where
  readable p := c.auth.readable p ∧ (borrow base c.cpu).protected p
  writable p := c.auth.writable p ∧ (borrow base c.cpu).exclusive p
  executable p := c.auth.executable p ∧ textFootprint base p

theorem textShared {base : Val} {s : Cpu} {p : Val} (inside : textFootprint base p) : shared base s p := by
  rcases inside with hit | hit
  · exact .inl hit
  · exact .inr (.inl hit)

theorem Call.borrowedCode {base : Val} (c : Call base) {image : List (Array UInt8)} {addr : Val}
    (valid : (⟨addr, byteLength image⟩ : Region).Valid) (exec : Executable image addr c.auth)
    (text : ∀ p, (⟨addr, byteLength image⟩ : Region).Contains p → textFootprint base p) :
    CodeAuthority image addr c.borrowed := by
  refine ⟨fun i fit => ⟨(exec i fit).1, (exec i fit).2, text _ (caller_region_contains_offset _ valid i fit)⟩, ?_⟩
  intro p x w
  exact w.2.elim (fun stack => c.stackShared p stack (textShared x.2))
    (fun output => c.outputShared p output (textShared x.2))

def Call.toInvocation {base : Val} (c : Call base) : Invocation base where
  cpu := c.cpu
  auth := c.borrowed
  entry := c.entry
  live := c.live
  code := c.code
  wrapperCode := c.borrowedCode c.wrapperFits c.wrapperCode (fun _ => Or.inl)
  child := c.child
  childCode := fun op => c.borrowedCode (c.childFits op) (c.childCode op) (fun _ h => .inr ⟨op, h⟩)
  wrapperFits := c.wrapperFits
  codeAligned := c.codeAligned
  childFits := c.childFits
  inputFits := c.inputFits
  rightFits := c.rightFits
  coefficientFits := c.coefficientFits
  outputFits := c.outputFits
  returnFits := c.returnFits
  stackFits := c.stackFits
  stackAligned := c.stackAligned
  inputAligned := c.inputAligned
  rightAligned := c.rightAligned
  outputAligned := c.outputAligned
  returnPC := c.returnPC
  addresses := c.addresses
  stackShared := c.stackShared
  outputShared := c.outputShared
  stackOutput := c.stackOutput
  stackRead p h := ⟨c.stackRead p h, .inr (.inl h)⟩
  stackWrite p h := ⟨c.stackWrite p h, .inl h⟩
  returnRead p h := ⟨c.returnRead p h, .inl (.inr (.inr (.inl h)))⟩
  inputRead p h := ⟨c.inputRead p h, .inl (.inr (.inr (.inr (.inl h))))⟩
  rightRead p h := ⟨c.rightRead p h, .inl (.inr (.inr (.inr (.inr (.inl h)))))⟩
  coefficientRead p h := ⟨c.coefficientRead p h, .inl (.inr (.inr (.inr (.inr (.inr h)))))⟩
  outputWrite p h := ⟨c.outputWrite p h, .inr h⟩
  inputValid := c.inputValid
  rightValid := c.rightValid
  coefficientLoaded := c.coefficientLoaded

theorem Call.scoped {base : Val} (c : Call base) : ScopedAuthority (borrow base c.cpu) c.borrowed :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (textShared h.2)⟩

structure Result {base : Val} (c : Call base) (out : Cpu) : Prop where
  serial : SerialResult c.toInvocation out
  frame : ∀ p, (borrow base c.cpu).protected p → ¬(borrow base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

theorem actual_result {base : Val} (c : Call base) (env : Environment (borrow base c.cpu)) :
    ∃ out events, ScheduledPath base c.auth env 0 c.cpu events out ∧ events.length ≤ 1772 ∧
      Result c out ∧ ∀ ev ∈ events, CallAccess (borrow base c.cpu) (ReportedAccess ev.1 ev.2.1 ev.2.2) := by
  obtain ⟨serial, events, path, cost, result⟩ := serial_addition c.toInvocation c.scoped
  have owned := path.accesses c.scoped
  obtain ⟨out, stepped, kept⟩ := path.scheduled c.toInvocation c.scoped env 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  change ScheduledPath base c.borrowed env 0 {c.cpu with mem := c.cpu.mem} events _ at stepped
  rw [initial] at stepped
  have wide := stepped.widen (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
  have dest : output c.cpu {serial with mem := out} = output c.cpu serial := by
    apply Vector.ext
    intro j hj
    simp only [output, pointAt, Vector.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (kept _ (.inr (.inr (caller_region_contains_offset _ c.outputFits j hj))))
  refine ⟨_, events, wide, cost, ⟨⟨?_, ?_, ?_, result.status, result.running, result.stack,
    result.link, result.platform, result.saved⟩, ?_⟩, owned⟩
  · simpa only [Call.toInvocation, dest] using result.coordinates
  · simpa only [Call.toInvocation, dest] using result.valid
  · simpa only [Call.toInvocation, dest] using result.affine
  · intro p held away
    exact (kept p held).trans (path.keeps p fun e here write => away ((owned e here).2.1 p write))

theorem actualPaired {base : Val} {c d : Call base} (same : SamePublic c.toInvocation d.toInvocation)
    (envC : Environment (borrow base c.cpu)) (envD : Environment (borrow base d.cpu)) :
    ∃ outC outD events, ScheduledPath base c.auth envC 0 c.cpu events outC ∧
      ScheduledPath base d.auth envD 0 d.cpu events outD := by
  obtain ⟨_, _, events, serialC, serialD⟩ := serialPaired same c.scoped d.scoped
  obtain ⟨_, pathC, _⟩ := serialC.scheduled c.toInvocation c.scoped envC 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  obtain ⟨_, pathD, _⟩ := serialD.scheduled d.toInvocation d.scoped envD 0 d.cpu.mem (KeepsBorrowed.refl _ _)
  have startC : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  have startD : ({d.cpu with mem := d.cpu.mem} : Cpu) = d.cpu := by cases d.cpu; rfl
  change ScheduledPath base c.borrowed envC 0 {c.cpu with mem := c.cpu.mem} events _ at pathC
  rw [startC] at pathC
  change ScheduledPath base d.borrowed envD 0 {d.cpu with mem := d.cpu.mem} events _ at pathD
  rw [startD] at pathD
  exact ⟨_, _, events, pathC.widen (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1),
    pathD.widen (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun {base} c => Environment (borrow base c.cpu)
  Profile := fun _ => Event → Nat
  scope := fun {base} c => borrow base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => 1772
  scheduled := fun {base} c env events out => ScheduledPath base c.auth env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledPath base c.auth env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := fun c d => SamePublic c.toInvocation d.toInvocation

namespace crypto_ed25519_point_add

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := actual_result c env
    exact ⟨out, events, run, count, value, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ grants e seen⟩
  · intro base c d envC envD same profile
    obtain ⟨outC, outD, events, runC, runD⟩ := actualPaired same envC envD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end crypto_ed25519_point_add
end Crypto.Ed25519.PointAdd.X86_64