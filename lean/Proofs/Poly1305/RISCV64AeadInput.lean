import Proofs.Poly1305.RISCV64AeadInit
import Proofs.Poly1305.RISCV64AeadEffects
import Proofs.Poly1305.AeadState

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ARM64.Imported (caller_region_read)

private def noWrite (s : CPU) (p : Word) : Prop :=
  ((s.mem.perm p).w && !(s.mem.perm p).x) = false

theorem AeadReplay.keeps_readonly {mode base s t events} (run : AeadReplay mode base s events t)
    (p : Word) (noStore : noWrite s p) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | poly path =>
    induction path with
    | nil => rfl
    | @step s t r op events _ _ allowed _ ih =>
      have keep := op.protected_cell s p allowed noStore
      have protect : noWrite (op.step s) p := by unfold noWrite; rw [op.permissions]; exact noStore
      exact (ih protect).trans keep
  | block path platform =>
    clear platform
    induction path with
    | nil => rfl
    | @step s out op code events _ allowed _ ih =>
      have keep := Op.protected_cell (.core op) s p allowed noStore
      have protect : noWrite (op.step s) p := by unfold noWrite; rw [op.perm]; exact noStore
      exact (ih protect).trans keep
  | cipher path platform =>
    clear platform
    induction path with
    | nil => rfl
    | @step s out op code events _ allowed _ ih =>
      have keep := Op.protected_cell (.core op) s p allowed noStore
      have protect : noWrite (op.step s) p := by unfold noWrite; rw [op.perm]; exact noStore
      exact (ih protect).trans keep
  | @append s t u first last path _ a b =>
    have protect : noWrite t p := by unfold noWrite; rw [path.permissions]; exact noStore
    exact (b protect).trans (a noStore)

theorem AeadReplay.input_cells {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (r : Region)
    (member : r ∈ aeadInputs call.cpu call.text call.aad) (p : Word) (inside : r.Contains p) :
    s.mem.cells p = call.cpu.mem.cells p := by
  apply prior.keeps_readonly
  unfold noWrite
  cases writable : (call.cpu.mem.perm p).w && !(call.cpu.mem.perm p).x
  · rfl
  · rcases call.permissions.write p writable with stack | output
    · exact (call.stackInputs _ member _ ⟨stack, inside⟩).elim
    · exact (call.outputInputs _ member _ ⟨output, inside⟩).elim

theorem AeadReplay.text_encoding {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) :
    EncodedByteList s.mem (aeadText call.cpu call.text).base call.text :=
  call.textEncoding.preserved call.textLayout (Nat.le_refl _) (call.extent (aeadText call.cpu call.text) (by simp [aeadInputs]))
    (prior.input_cells call (aeadText call.cpu call.text) (by simp [aeadInputs]))

theorem AeadReplay.aad_encoding {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) :
    EncodedByteList s.mem (aeadAad call.cpu call.aad).base call.aad :=
  call.aadEncoding.preserved call.aadLayout (Nat.le_refl _) (call.extent (aeadAad call.cpu call.aad) (by simp [aeadInputs]))
    (prior.input_cells call (aeadAad call.cpu call.aad) (by simp [aeadInputs]))

theorem AeadInvocation.aad_count_fits {base mode} (call : AeadInvocation base mode) : call.aad.bytes.size < 2 ^ 64 := by
  have extent := call.extent (aeadAad call.cpu call.aad) (by simp [aeadInputs])
  change (aeadAad call.cpu call.aad).base.toNat + call.aad.size ≤ 2 ^ 64 at extent
  obtain ⟨_, _, _, _⟩ := call.aadLayout
  omega

theorem AeadReplay.text_source {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s)
    (text : s.reg 19#5 = (aeadText call.cpu call.text).base) :
    textSource s = (aeadPayload (aeadText call.cpu call.text).base call.text).base := by
  rw [textSource, text, (prior.text_encoding call).offset, aeadPayload, BitVec.add_comm]

theorem AeadReplay.aad_source {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s)
    (aad : s.reg 20#5 = (aeadAad call.cpu call.aad).base) :
    aadSource s = (aeadPayload (aeadAad call.cpu call.aad).base call.aad).base ∧
      aadCount s = BitVec.ofNat 64 call.aad.bytes.size := by
  constructor
  · rw [aadSource, aad, (prior.aad_encoding call).offset, aeadPayload, BitVec.add_comm]
  · rw [aadCount, aad, (prior.aad_encoding call).count]

theorem AeadInvocation.header_read {base mode} (call : AeadInvocation base mode) (r : Region)
    (member : r ∈ aeadReads call.cpu call.text call.aad) (valid : r.Valid)
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    call.cpu.mem.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
  caller_region_read _ r valid (call.inputRead r member) off 8 fits

theorem AeadInvocation.text_header {base mode} (call : AeadInvocation base mode) :
    (aeadHeader (aeadText call.cpu call.text).base).Valid := by
  have extent := call.extent (aeadText call.cpu call.text) (by simp [aeadInputs])
  change (aeadText call.cpu call.text).base.toNat + call.text.size ≤ 2 ^ 64 at extent
  change (aeadText call.cpu call.text).base.toNat + 24 ≤ 2 ^ 64
  obtain ⟨a, _, b, _⟩ := call.textLayout
  omega

theorem AeadInvocation.aad_header {base mode} (call : AeadInvocation base mode) :
    (aeadHeader (aeadAad call.cpu call.aad).base).Valid := by
  have extent := call.extent (aeadAad call.cpu call.aad) (by simp [aeadInputs])
  change (aeadAad call.cpu call.aad).base.toNat + call.aad.size ≤ 2 ^ 64 at extent
  change (aeadAad call.cpu call.aad).base.toNat + 24 ≤ 2 ^ 64
  obtain ⟨a, _, b, _⟩ := call.aadLayout
  omega

end Crypto.Poly1305.RISCV64
