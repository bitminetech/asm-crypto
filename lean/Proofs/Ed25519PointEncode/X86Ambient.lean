import Proofs.Ed25519PointEncode.X86RootSerial

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess platformState savedReg)
open Crypto.Ed25519.FePow.X86_64 (fieldAt field_eq_of_bytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Add.X86_64 (memoryWords)

private abbrev Executable (bytes : List (Array UInt8)) (base : Val) (auth : Authority) :=
  ∀ i < byteLength bytes,
    canonical (base + BitVec.ofNat 64 i) = true ∧ auth.executable (base + BitVec.ofNat 64 i)

/-- The actual caller can grant permissions outside the encoder's borrowed footprint. -/
structure Call (base : Val) where
  cpu : Cpu
  auth : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  code : loaded encodeImage base cpu
  encodingCode : Executable encodeImage base auth
  power : loaded Crypto.Ed25519.FePow.X86_64.instructions (powerBase base) cpu
  powerCode : Executable Crypto.Ed25519.FePow.X86_64.instructions (powerBase base) auth
  multiplier : loaded Crypto.Ed25519.FePow.X86_64.childInstructions (multiplyBase base) cpu
  multiplierCode : Executable Crypto.Ed25519.FePow.X86_64.childInstructions (multiplyBase base) auth
  freeze : loaded Crypto.Ed25519.Freeze.x86Instructions (freezeBase base) cpu
  freezeCode : Executable Crypto.Ed25519.Freeze.x86Instructions (freezeBase base) auth
  encoderFits : (encoderRegion base).Valid
  powerFits : (Crypto.Ed25519.FePow.X86_64.wrapperArea (powerBase base)).Valid
  multiplierFits : (Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase base)).Valid
  freezeFits : (⟨freezeBase base, byteLength Crypto.Ed25519.Freeze.x86Instructions⟩ : Region).Valid
  exponentFits : (exponentRegion base).Valid
  inputFits : (inputRegion cpu).Valid
  outputFits : (outputRegion cpu).Valid
  returnFits : (returnRegion cpu).Valid
  stackFits : 392 ≤ (cpu.regs.get .rsp).toNat
  returnPC : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  addresses : ∀ p, (borrow base cpu).protected p → canonical p = true
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬readFootprint base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬readFootprint base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackRead : ∀ p, (stackRegion cpu).Contains p → auth.readable p
  stackWrite : ∀ p, (stackRegion cpu).Contains p → auth.writable p
  returnRead : ∀ p, (returnRegion cpu).Contains p → auth.readable p
  inputRead : ∀ p, (inputRegion cpu).Contains p → auth.readable p
  exponentRead : ∀ p, (exponentRegion base).Contains p → auth.readable p
  outputWrite : ∀ p, (outputRegion cpu).Contains p → auth.writable p
  inputValid : WellFormed (pointAt cpu)
  literal : (memoryWords cpu (exponentRegion base).base).bytes = inverseExponent
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  exponentAligned : (exponentRegion base).base.toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8

private def textFootprint (base : Val) (p : Address) : Prop :=
  (encoderRegion base).Contains p ∨
  (Crypto.Ed25519.FePow.X86_64.wrapperArea (powerBase base)).Contains p ∨
  (Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase base)).Contains p ∨
  (⟨freezeBase base, byteLength Crypto.Ed25519.Freeze.x86Instructions⟩ : Region).Contains p

def Call.borrowed {base : Val} (c : Call base) : Authority where
  readable p := c.auth.readable p ∧ (borrow base c.cpu).protected p
  writable p := c.auth.writable p ∧ (borrow base c.cpu).exclusive p
  executable p := c.auth.executable p ∧ textFootprint base p

private theorem textShared {base : Val} {s : Cpu} {p : Address} (h : textFootprint base p) :
    readFootprint base s p := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

private theorem codeAuthority {base : Val} (c : Call base) {image : List (Array UInt8)} {addr : Val}
    (valid : (⟨addr, byteLength image⟩ : Region).Valid) (exec : Executable image addr c.auth)
    (text : ∀ p, (⟨addr, byteLength image⟩ : Region).Contains p → textFootprint base p) :
    CodeAuthority image addr c.borrowed := by
  refine ⟨?_, ?_⟩
  · intro i fits
    exact ⟨(exec i fits).1, (exec i fits).2,
      text _ (caller_region_contains_offset _ valid i fits)⟩
  · intro p x w
    exact w.2.elim (fun stack => c.stackShared p stack (textShared x.2))
      (fun output => c.outputShared p output (textShared x.2))

private theorem multiplierArea (base : Val) :
    Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase base) =
      ⟨multiplyBase base, byteLength Crypto.Ed25519.FePow.X86_64.childInstructions⟩ := by
  have address : (Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase base)).base =
      multiplyBase base := by
    simp only [Crypto.Ed25519.FePow.X86_64.multiplierArea, powerBase, multiplyBase, BitVec.add_assoc]
    rfl
  exact congrArg (fun p => (⟨p, byteLength Crypto.Ed25519.FePow.X86_64.childInstructions⟩ : Region)) address

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def Call.toInvocation {base : Val} (c : Call base) : Invocation base where
  cpu := c.cpu
  auth := c.borrowed
  entry := c.entry
  live := c.live
  code := c.code
  power := c.power
  multiplier := c.multiplier
  freeze := c.freeze
  encoderFits := c.encoderFits
  powerFits := c.powerFits
  multiplierFits := c.multiplierFits
  freezeFits := c.freezeFits
  exponentFits := c.exponentFits
  inputFits := c.inputFits
  outputFits := c.outputFits
  returnFits := c.returnFits
  stackFits := c.stackFits
  returnPC := c.returnPC
  addresses := c.addresses
  stackShared := c.stackShared
  outputShared := c.outputShared
  stackOutput := c.stackOutput
  inputValid := c.inputValid
  literal := c.literal
  encodingCode := codeAuthority c c.encoderFits c.encodingCode (fun _ h => .inl h)
  powerCode := codeAuthority c c.powerFits c.powerCode (fun _ h => .inr (.inl h))
  multiplierCode := codeAuthority c ((multiplierArea base) ▸ c.multiplierFits) c.multiplierCode
    (fun _ h => .inr (.inr (.inl ((multiplierArea base).symm ▸ h))))
  freezeCode := codeAuthority c c.freezeFits c.freezeCode (fun _ h => .inr (.inr (.inr h)))
  stackRead := fun p h => ⟨c.stackRead p h, .inr (.inl h)⟩
  stackWrite := fun p h => ⟨c.stackWrite p h, .inl h⟩
  returnRead := fun p h => ⟨c.returnRead p h, .inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))⟩
  inputRead := fun p h => ⟨c.inputRead p h, .inl (.inr (.inr (.inr (.inr (.inr (.inr h))))))⟩
  exponentRead := fun p h => ⟨c.exponentRead p h, .inl (.inr (.inr (.inr (.inr (.inl h)))))⟩
  outputWrite := fun p h => ⟨c.outputWrite p h, .inr h⟩
  permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (textShared h.2)⟩

theorem Call.powerAlignment {base : Val} (c : Call base) : PowerAlignment c.toInvocation :=
  ⟨c.inputAligned, c.exponentAligned, c.stackAligned⟩

def Call.Environment {base : Val} (c : Call base) :=
  Crypto.X86_64.Environment (borrow base c.cpu)

theorem Call.ambientSchedule {base : Val} (c : Call base) {env : c.Environment}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (path : ScheduledPath base c.borrowed env tick s events out) :
    ScheduledPath base c.auth env tick s events out :=
  path.widen (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)

structure ReferenceResult {base : Val} (c : Call base) (out : Cpu) : Prop extends EncoderResult c.toInvocation out where
  platform : platformState out = platformState c.cpu
  shared : ∀ p, readFootprint base c.cpu p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem scheduleReference {base : Val} (c : Call base) (env : c.Environment)
    {t : Cpu} {events : List Event} (path : NativePath base c.borrowed c.cpu events t)
    (result : EncoderResult c.toInvocation t) :
    ∃ out, ScheduledPath base c.auth env 0 c.cpu events out ∧
      ReferenceResult c out ∧ ∀ e ∈ events, CallAccess (borrow base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m, ran, kept⟩ := path.scheduled c.toInvocation env 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have original : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  have actual : ScheduledPath base c.borrowed env 0 {c.cpu with mem := c.cpu.mem} events
      {t with mem := m} := ran
  rw [original] at actual
  have ownership := path.accesses c.toInvocation.permissions
  refine ⟨{t with mem := m}, c.ambientSchedule actual, ⟨?_, path.platform, ?_⟩, ownership⟩
  · refine ⟨result.pc, result.live, result.stack, result.status, result.saved, ?_⟩
    apply Eq.trans _ result.bytes
    apply field_eq_of_bytes
    intro i
    exact (kept _ (.inr (.inr (caller_region_contains_offset _ c.outputFits _ i.isLt))))
  · intro p present
    have readonly : ¬(borrow base c.cpu).exclusive p :=
      fun h => h.elim (fun stack => c.stackShared p stack present) (fun output => c.outputShared p output present)
    exact (kept p (.inl present)).trans (path.keepsIn ownership p readonly)

theorem actual_reference {base : Val} (c : Call base) (env : c.Environment) :
    ∃ out events, ScheduledPath base c.auth env 0 c.cpu events out ∧ events.length ≤ instructionBound ∧
      ReferenceResult c out ∧ ∀ e ∈ events, CallAccess (borrow base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨t, events, path, bound, result⟩ := serialEncoder c.toInvocation c.powerAlignment
  obtain ⟨out, ran, proved, owned⟩ := scheduleReference c env path result
  exact ⟨out, events, ran, bound, proved, owned⟩

end Crypto.Ed25519.PointEncode.X86_64
