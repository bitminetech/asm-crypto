import Proofs.Secp256k1PointDouble.X86FromInput
import Proofs.Poly1305.X86BlocksFrameAccess

namespace Crypto.Secp256k1.PointDouble.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted dataEvents dataEvents_append execute_append
  localAccesses data_grants_of_events push_observations return_observations pushData popData)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private theorem word_events (shape : CopyLayout) (i : Nat) (s : Cpu) (live : s.ms = none) :
    dataEvents (copyAt shape i) s = some
      [⟨false, (source shape s).base + BitVec.ofNat 64 (8 * i), 8⟩,
        ⟨true, (destination shape s).base + BitVec.ofNat 64 (8 * i), 8⟩] := by
  let rd : Instr :=
    ⟨.mov .q (.reg .rcx) (.mem (fromReg shape.fromReg (BitVec.ofNat 64 (shape.fromOffset + 8 * i)))),
      shape.loadWidth i⟩
  let wr : Instr :=
    ⟨.mov .q (.mem (fromReg shape.toReg (BitVec.ofNat 64 (shape.toOffset + 8 * i)))) (.reg .rcx),
      shape.storeWidth i⟩
  have a : localAccesses s rd = some [⟨false, (source shape s).base + BitVec.ofNat 64 (8 * i), 8⟩] := by
    simp [rd, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, source, BitVec.ofNat_add, BitVec.add_assoc]
  have b : localAccesses (X86.step rd s) wr =
      some [⟨true, (destination shape s).base + BitVec.ofNat 64 (8 * i), 8⟩] := by
    unfold rd
    rw [step_mov_reg_mem _ _ _ live rfl]
    simp [wr, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, Cpu.setRip, Cpu.setReg,
      Regs.get_set_ne, Ne.symm shape.notTarget, destination, BitVec.ofNat_add, BitVec.add_assoc]
  change dataEvents [rd, wr] s = _
  simp only [dataEvents, a, b, Option.bind_some, Option.map_some, List.append_nil]
  rfl

theorem copy_data (shape : CopyLayout) (n : Nat) (s : Cpu) (live : s.ms = none) :
    dataEvents (copies shape n) s = some ((List.range n).flatMap fun i =>
      [⟨false, (source shape s).base + BitVec.ofNat 64 (8 * i), 8⟩,
        ⟨true, (destination shape s).base + BitVec.ofNat 64 (8 * i), 8⟩]) := by
  have parts (n : Nat) : copies shape (n + 1) = copies shape n ++ copyAt shape n := by
    rw [copies, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have kept (i : Nat) : (execute (copies shape i) s).ms = none ∧
      ∀ r : GPR, r ≠ .rcx → (execute (copies shape i) s).regs.get r = s.regs.get r := by
    induction i with
    | zero => exact ⟨live, fun _ _ => rfl⟩
    | succ i ih =>
      rw [parts, execute_append, one_word _ _ _ ih.1]
      exact ⟨ih.1, fun r outside => (Regs.get_set_ne _ _ _ _ (Ne.symm outside)).trans (ih.2 r outside)⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    have p := kept n
    have a : source shape (execute (copies shape n) s) = source shape s := by
      unfold source
      rw [p.2 _ shape.notSource]
    have b : destination shape (execute (copies shape n) s) = destination shape s := by
      unfold destination
      rw [p.2 _ shape.notTarget]
    rw [parts, dataEvents_append, ih, word_events _ _ _ p.1, a, b, List.range_succ, List.flatMap_append]
    rfl

theorem copy_grants {a : Authority} (shape : CopyLayout) (s : Cpu) (live : s.ms = none)
    (read : ∀ i < 12, DataPermitted a ⟨false, (source shape s).base + BitVec.ofNat 64 (8 * i), 8⟩)
    (write : ∀ i < 12, DataPermitted a ⟨true, (destination shape s).base + BitVec.ofNat 64 (8 * i), 8⟩) :
    DataGrants a (copies shape 12) s := by
  apply data_grants_of_events (copy_data _ _ _ live)
  intro event present
  obtain ⟨i, bounded, present⟩ := List.mem_flatMap.mp present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact read i (List.mem_range.mp bounded)
  · exact write i (List.mem_range.mp bounded)

theorem open_data (s : Cpu) (live : s.ms = none) :
    dataEvents (enter ++ setup) s = some (pushData saveSlots (s.regs.get .rsp)) := by
  unfold enter
  rw [dataEvents_append, dataEvents_append, push_observations _ _ live]
  rfl

theorem close_data (s : Cpu) (live : s.ms = none) :
    dataEvents leave s = some (popData returnSlots (s.regs.get .rsp + 296#64)) := by
  exact return_observations s 296#64 7 live

end Crypto.Secp256k1.PointDouble.X86_64
