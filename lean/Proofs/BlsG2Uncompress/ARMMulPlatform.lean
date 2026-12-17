import Proofs.BlsG2Uncompress.ARMPlatformScan
import Proofs.BlsG2Uncompress.ARMAmbientView
import Proofs.BlsFp2MulStandard.ARMRegisters

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State Instr Program)
open Crypto.AES128CTR.ARM64 (instruction_register_frame preservesRegisters)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Crypto.BlsFp2MulStandard.ARM64 (controlRegisters)
open Crypto.ChaCha20.ARM64 (execute)

private theorem fetch_extent (program : Program) (pc : Address) (op : Instr)
    (fetched : program.fetch pc = some op) :
    let off := (pc - program.base).toNat
    off % 4 = 0 ∧ off < program.code.length := by
  unfold Program.fetch Program.readWordOff at fetched
  split at fetched
  · cases fetched
  · split at fetched
    · cases fetched
    · rename_i multiple
      dsimp only
      refine ⟨Classical.not_not.mp multiple, ?_⟩
      by_contra! past
      have empty := List.drop_eq_nil_iff.mpr past
      simp only [empty, Option.bind_none] at fetched
      cases fetched


private theorem checked_member (image : Address → Program) (ops : List Instr) (start i : Nat)
    (checked : checkStraightLine image start ops = true) (bound : i < ops.length)
    {op : Instr} (atSite : decodeAt image (start + 4 * i) = some op) : op ∈ ops := by
  induction ops generalizing start i with
  | nil => cases bound
  | cons head tail ih =>
    simp only [checkStraightLine, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, _⟩, _⟩, _⟩, rest⟩ := checked
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, decoded] at atSite
      exact List.mem_cons.mpr (.inl (Option.some.inj atSite).symm)
    | succ i =>
      rw [show start + 4 * (i + 1) = start + 4 + 4 * i by omega] at atSite
      exact List.mem_cons.mpr (.inr (ih _ i rest (Nat.lt_of_succ_lt_succ bound) atSite))

private theorem program_fetch (bytes : Array UInt8) (base pc : Address) :
    (Crypto.HMACSHA256.ARM64.programAt ⟨0,bytes⟩ base).fetch pc =
      decodeAt (Crypto.HMACSHA256.ARM64.programAt ⟨0,bytes⟩) (pc - base).toNat := rfl

theorem mul_frame (base : Address) (s : State) (op : Instr)
    (seen : (imageAt base .multiply).fetch s.pc = some op) : Platform s (execute op s) := by
  have ⟨aligned, fits⟩ := fetch_extent _ _ _ seen
  rw [image_extent] at fits
  change (s.pc - mulAt base).toNat < 4720 at fits
  change (s.pc - mulAt base).toNat % 4 = 0 at aligned
  let i := (s.pc - mulAt base).toNat / 4
  have bound : i < BlsFp2MulStandard.ARM64.code.length := by
    rw [BlsFp2MulStandard.ARM64.exact_code.2]
    unfold i
    omega
  have decoded : decodeAt BlsFp2MulStandard.ARM64.image (0 + 4 * i) = some op := by
    rw [show 0 + 4 * i = (s.pc - mulAt base).toNat by unfold i; omega]
    change (BlsFp2MulStandard.ARM64.image (mulAt base)).fetch s.pc = _ at seen
    rw [BlsFp2MulStandard.ARM64.image, program_fetch] at seen
    exact seen
  have member := checked_member _ _ _ _ BlsFp2MulStandard.ARM64.image_decodes bound decoded
  have stable := instruction_register_frame controlRegisters s op
    (List.all_eq_true.mp BlsFp2MulStandard.ARM64.code_keeps_control op member)
  refine ⟨?_, stable.vectors, stable.fpsr, stable.threadPointer⟩
  intro r kept
  have index : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp kept)
  subst r
  exact stable.regs _ (by decide)

#print axioms mul_frame

end Crypto.BlsG2Uncompress.ARM64
