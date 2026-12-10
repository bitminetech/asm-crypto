import Models.BlsFpInverseStandardImage
import Reference.BlsFpInverse
import Proofs.RISCV64.SailExtensions
import Proofs.RISCV64.SailChunkFetch
import Proofs.RISCV64.SailChunkRun

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def linkImmediate : BitVec 12 := -1850

def linkInstruction : instruction := .JALR (linkImmediate, .Regidx 1, .Regidx 1)

def linkStep (s : CPU) : CPU :=
  { s.put 1#5 (s.pc + 4#64) with pc := (s.reg 1#5 + linkImmediate.signExtend 64) &&& ~~~1#64 }

private theorem link_instruction_effect (m : Machine) (s : CPU) (view : StateAgrees m s)
    (board : ScalarBoard m) :
    (executeSupported linkInstruction).run (setNextPC m (s.pc + 4#64)) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (s.pc + 4#64))
          ((s.reg 1#5 + linkImmediate.signExtend 64) &&& ~~~1#64)) 1#5 (s.pc + 4#64)) := by
  let link := s.pc + 4#64
  let next := setNextPC m link
  have registers := view.regs.next link
  have nextBoard := board.of_system (SystemRegistersAgree.setNextPC m link)
  have noExtensions := zicfilp_disabled_in_machine next nextBoard.privilege nextBoard.security
  exact run_JALR next s registers 1#5 1#5 linkImmediate link _ (lookup_setNextPC m link)
    nextBoard.misa (by decide) noExtensions

private def retainedMachine (m : Machine) (s : CPU) : Machine :=
  let link := s.pc + 4#64
  let target := (linkStep s).pc
  writeGpr (setNextPC (setNextPC m link) target) 1#5 link

private theorem retained_next (m : Machine) (s : CPU) :
    (retainedMachine m s).regs.get? .nextPC = some (linkStep s).pc :=
  (lookup_writeGpr_nextPC _ _ _).trans (lookup_setNextPC _ _)

private theorem retained_effect (m : Machine) (s : CPU) (view : StateAgrees m s)
    (board : ScalarBoard m) :
    (retireScalar 4 linkInstruction).run m =
      .ok true (setPC (retainedMachine m s) (linkStep s).pc) :=
  run_retireScalar m (retainedMachine m s) s view.regs 4 linkInstruction (linkStep s).pc
    (link_instruction_effect m s view board) (retained_next m s)

private theorem retained_registers (m : Machine) (s : CPU) (view : StateAgrees m s) :
    RegistersAgree (setPC (retainedMachine m s) (linkStep s).pc) (linkStep s) :=
  (((view.regs.next (s.pc + 4#64)).next (linkStep s).pc).put 1#5 (s.pc + 4#64)).setPC (linkStep s).pc

private theorem retained_memory (m : Machine) (s : CPU) :
    (setPC (retainedMachine m s) (linkStep s).pc).mem = m.mem := by
  change (retainedMachine m s).mem = m.mem
  unfold retainedMachine
  rw [writeGpr_mem]
  rfl

private theorem retained_system (m : Machine) (s : CPU) :
    SystemRegistersAgree m (setPC (retainedMachine m s) (linkStep s).pc) := by
  unfold retainedMachine
  exact (((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _)).trans
    (SystemRegistersAgree.writeGpr _ _ _)).trans (SystemRegistersAgree.setPC _ _)

private def linkProject (decoded : Nat × instruction) : Option Unit :=
  match decoded with
  | (4, .JALR (0x8c6#12, .Regidx 1#5, .Regidx 1#5)) => some ()
  | _ => none

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem link_decode_at (m : Machine) (board : ScalarBoard m) :
    ChunkImageDecodeAt linkProject (fun _ => some ()) riscvInstructions m 20 := by
  sail_decode32 0x8c6080e7#32 in m under (board.decode) as linkProject agrees (some ())

theorem link_decode (m : Machine) (board : ScalarBoard m) :
    let bytes := riscvInstructions[20]!
    decodeResult m (fun off => bytes[off]!.toBitVec) 0 bytes.size =
      some (4, .ok linkInstruction m) := by
  obtain ⟨width, ast, op, decoded, shape, _⟩ := link_decode_at m board
  cases op
  have known : width = 4 ∧ ast = linkInstruction := by
    unfold linkProject at shape
    split at shape
    · rename_i exactPair
      exact ⟨congrArg Prod.fst exactPair, congrArg Prod.snd exactPair⟩
    · contradiction
  rcases known with ⟨rfl, rfl⟩
  exact decoded

attribute [local irreducible] retainedMachine linkInstruction linkStep

/-- The fixed-width AUIPC/JALR call keeps linked offsets independent of linker relaxation. -/
theorem link_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (board : ScalarBoard m) : RetiresTo m 4 linkInstruction (linkStep s) := by
  unfold RetiresTo
  refine ⟨setPC (retainedMachine m s) (linkStep s).pc, retained_effect m s view board, ?_, retained_system m s⟩
  refine ⟨retained_registers m s view, ?_⟩
  have mem : (linkStep s).mem = s.mem := by unfold linkStep; rfl
  rw [mem]
  exact view.ram.of_mem_eq (retained_memory m s)

private def linkSite : Crypto.Keccak256.DecodedBytes (fun _ => some ()) (fun _ => 4)
    riscvInstructions 0 46 () :=
  ⟨riscvInstructions.take 20, riscvInstructions[20]!, riscvInstructions.drop 21,
    by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

theorem linked_sail_step {base : Addr} {s : CPU} {m : Machine}
    (pc : s.pc = base + 46#64) (even : s.pc.toNat % 2 = 0)
    (loaded : Crypto.Keccak256.CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base riscvInstructions)
    (placed : ChunkCodePlacement riscvInstructions base s.mem)
    (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ out, stepScalar.run m = .ok (some linkInstruction) out ∧
      StateAgrees out (linkStep s) ∧ SystemRegistersAgree m out := by
  have atSite : s.pc = base + BitVec.ofNat 64 46 := pc
  obtain ⟨_, fetch⟩ := placed.site_fetch linkSite atSite even
  obtain ⟨_, _, bytes⟩ := DecodedBytes.live_chunk linkSite loaded
  have decoded : decodeFetched m (instructionBits s.mem s.pc) = some (4, .ok linkInstruction m) := by
    rw [atSite]
    exact decodeFetched_of_chunk bytes (link_decode m board)
  obtain ⟨out, execute, related, stable⟩ := link_retires m s view board
  exact ⟨out, stepScalar_of_fetch (board.fetch view.regs.pc view.ram fetch) decoded board.compressed execute,
    related, stable⟩

end Crypto.BlsFpInverse.RISCV64.Standard
