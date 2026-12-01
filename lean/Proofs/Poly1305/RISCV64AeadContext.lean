import Proofs.Poly1305.RISCV64AeadLinked

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (instructionAt)

private def keepsRuntime (op : Op) : Bool := op.target != some 3#5 && op.target != some 4#5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
private theorem aead_code_keeps (mode : AeadMode) :
    (aeadRoutines mode).all (fun r => ((decoded (routineInstructions r)).getD []).all
      (fun row => keepsRuntime row.2)) = true := by
  cases mode <;> decide +kernel

private theorem decoded_keeps {mode r off op} (member : r ∈ aeadRoutines mode)
    (parsed : decodeAt (routineInstructions r) off = some op) : keepsRuntime op = true := by
  have table := List.all_eq_true.mp (aead_code_keeps mode) r member
  unfold decodeAt instructionAt at parsed
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨row, found, actual⟩ := Option.bind_eq_some_iff.mp lookup
  rw [scanned, Option.getD_some] at table
  exact Option.some.inj actual ▸ List.all_eq_true.mp table row (List.mem_of_find?_eq_some found)

private theorem fetched_keeps {base mode r s op} (member : r ∈ aeadRoutines mode)
    (code : loaded (routineInstructions r) (routineAddress base r) s)
    (fetched : fetch (routineInstructions r) (routineAddress base r) s = some op) :
    keepsRuntime op = true := by
  let origin := routineAddress base r
  let offset := (s.pc - origin).toNat
  cases parsed : decodeAt (routineInstructions r) offset with
  | none =>
    change ((decodeAt _ offset).bind fun i =>
      decodeChunk (Crypto.Keccak256.fetchBytes (fun p => UInt8.ofBitVec (s.mem.read8 p)) s.pc i.width)) =
      some op at fetched
    rw [parsed] at fetched
    contradiction
  | some actual =>
    have pc : s.pc = origin + BitVec.ofNat 64 offset := (address_reconstruct _ _).symm
    have reads := fetch_loaded code pc (s.pc - origin).isLt parsed
    have eq := Option.some.inj (reads.symm.trans fetched)
    exact eq ▸ decoded_keeps member parsed

private theorem LinkedReplay.aead_runtime {mode base s t events}
    (run : LinkedReplay (aeadRoutines mode) base s events t)
    (image : ∀ r ∈ aeadRoutines mode, loaded (routineInstructions r) (routineAddress base r) s)
    (grants : ∀ r ∈ aeadRoutines mode, CodeGrants (routineInstructions r) (routineAddress base r) s) :
    t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5 := by
  induction run with
  | nil => exact ⟨rfl, rfl⟩
  | @step s t r op events member fetches allowed rest ih =>
    have keep := fetched_keeps member (image r member) fetches
    simp only [keepsRuntime, Bool.and_eq_true, bne_iff_ne] at keep
    obtain ⟨gp, tp⟩ := ih
      (fun r member => loaded_after_instruction (image r member) (grants r member) allowed)
      (fun r member => (grants r member).keep op)
    exact ⟨gp.trans (op.keeps_register _ _ keep.1), tp.trans (op.keeps_register _ _ keep.2)⟩

theorem AeadReplay.context {mode base s t events} (run : AeadReplay mode base s events t)
    (image : ∀ r ∈ aeadRoutines mode, loaded (routineInstructions r) (routineAddress base r) s)
    (grants : ∀ r ∈ aeadRoutines mode, CodeGrants (routineInstructions r) (routineAddress base r) s) :
    t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5 := by
  induction run with
  | poly path => exact path.aead_runtime image grants
  | block _ context => exact context
  | cipher _ context => exact context
  | append left _ front back =>
    have loadedNext r member := left.keeps_code (grants r member) (image r member)
    obtain ⟨gp, tp⟩ := front image grants
    obtain ⟨gp', tp'⟩ := back (fun r h => (loadedNext r h).2) (fun r h => (loadedNext r h).1)
    exact ⟨gp'.trans gp, tp'.trans tp⟩

end Crypto.Poly1305.RISCV64
