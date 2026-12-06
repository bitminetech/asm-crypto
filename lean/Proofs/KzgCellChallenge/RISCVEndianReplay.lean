import Proofs.KzgCellChallenge.RISCVEndian
import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access Width Instruction)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded CodeGrants DataGrants
  dataEvents dataEvents_append data_grants_of_events fragment_replay)

def endianAddress (site : EndianSite) (s : CPU) (j : Nat) : Addr :=
  s.reg site.dest + BitVec.ofNat 64 (site.disp + j)

theorem octet_events (s : CPU) (src dest : Reg) (disp i : Nat) (away : dest ≠ 5#5) :
    dataEvents (storeOctet src dest disp i) s =
      [.write (s.reg dest + BitVec.ofNat 64 (disp + i)) .byte] := by
  simp only [storeOctet, dataEvents, liftInstruction, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, List.nil_append,
    List.append_nil, Crypto.RISCV64.reg_put]
  have diff : dest ≠ (5 : Reg) := away
  by_cases zero : dest = (0 : Reg)
  · have zeroValue : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
    simp [zero, zeroValue]
  · have zeroBits : dest ≠ 0#5 := zero
    simp [zero, zeroBits, away, diff, Crypto.RISCV64.reg_advance]

theorem prefix_destination (site : EndianSite) (s : CPU) (n : Nat) :
    (endianPrefix site s n).reg site.dest = s.reg site.dest := by
  cases n <;> cases site <;>
    simp (config := {decide := true}) [endianPrefix, EndianSite.source, EndianSite.dest,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write]

theorem endian_events (site : EndianSite) (s : CPU) (n : Nat) (fits : n ≤ 8) :
    dataEvents ((List.range n).flatMap (storeOctet site.source site.dest site.disp)) s =
      (List.range n).map (fun j => Access.write (endianAddress site s j) .byte) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, dataEvents_append, ih (by omega), endian_prefix _ _ _ (by omega),
      octet_events _ _ _ _ _ (by cases site <;> decide), prefix_destination]
    rfl

theorem endian_path {image : Image} {base : Addr} {s : CPU} (site : EndianSite)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s)
    (write : ∀ j < 8, s.mem.canWrite (endianAddress site s j) 1 = true) :
    ∃ observed, Replay image.chunks base s (endianCode site) observed (endianState site s) := by
  have data : DataGrants (endianCode site) s := by
    apply data_grants_of_events
    change ∀ a, a ∈ dataEvents ((List.range 8).flatMap (storeOctet site.source site.dest site.disp)) s → _
    rw [endian_events _ _ _ (by decide)]
    intro a hit
    obtain ⟨j, index, rfl⟩ := List.mem_map.mp hit
    have inside := List.mem_range.mp index
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using write j inside
  obtain ⟨obs, replay⟩ := fragment_replay (exact_endian image site) pc code exec data
  exact ⟨obs, endian_effect site s ▸ replay⟩

theorem endian_execute_path {image : Image} {base : Addr} {s : CPU} (site : EndianSite)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s)
    (write : ∀ j < 8, s.mem.canWrite (endianAddress site s j) 1 = true) :
    ∃ observed, Replay image.chunks base s (endianCode site) observed (execute (endianCode site) s) := by
  obtain ⟨observed, run⟩ := endian_path site pc code exec write
  exact ⟨observed, (endian_effect site s).symm ▸ run⟩

theorem endian_pc (site : EndianSite) (s : CPU) :
    (execute (endianCode site) s).pc = s.pc + 64#64 := by
  rw [endian_effect]
  rfl

end Crypto.Kzg.CellChallenge.RISCV64
