import Proofs.P256PointLoad.X86FramePath
import Proofs.P256PointLoad.X86Range

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted dataEvents dataEvents_append execute_append
  data_grants_of_events localAccesses)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

def inputOffset (second : Bool) : Nat := if second then 33 else 1
def checkOffset (second : Bool) : Nat := if second then 130 else 45
def rejectionOffset (second : Bool) : Val := if second then 0x12a else 0x17f

theorem coordinate_checked (second : Bool) :
    checkPath (checkOffset second) (rangeCheck (inputOffset second) (rejectionOffset second)) = true := by
  cases second <;> decide +kernel

def inputReads (p : Val) (off : Nat) : List DataAccess :=
  [off, off + 8, off + 16, off + 24].map (fun k => ⟨false, p + BitVec.ofNat 64 k, 8⟩)

def modulusReads (p : Val) : List DataAccess :=
  [0, 8, 16, 24].map (fun k => ⟨false, p + k, 8⟩)

private theorem load_word_observation (s : Cpu) (r : GPR) (off : Nat) :
    dataEvents (decodeWord r off) s = some [⟨false, s.regs.get .rbp + BitVec.ofNat 64 off, 8⟩] := by
  simp [decodeWord, dataEvents, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]

private theorem load_observations (s : Cpu) (off : Nat) (live : s.ms = none) :
    dataEvents (loadCoordinate off) s = some (inputReads (s.regs.get .rbp) off) := by
  simp (config := {decide := true}) only [loadCoordinate, inputReads, dataEvents_append, execute_append,
    load_word_observation, wordEffect, loadedWord, Regs.get_set_ne, live, Option.bind_some, Option.map_some,
    List.singleton_append, List.map_cons, List.map_nil]
  rfl

private theorem compare_observations (s : Cpu) (live : s.ms = none) :
    dataEvents compareModulus s = some (modulusReads (s.regs.get .r15)) := by
  simp (config := {decide := true}) [compareModulus, compareWord, modulusReads, dataEvents, dataEvents_append,
    execute_append, copy_input, copyInput, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, live,
    step_sub_operand, step_sbb_operand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.get_set_ne]

theorem coordinate_observations (s : Cpu) (off : Nat) (rejectAt : Val) (live : s.ms = none) :
    dataEvents (rangeCheck off rejectAt) s = some (inputReads (s.regs.get .rbp) off ++ modulusReads (s.regs.get .r15)) := by
  let decoded := execute (loadCoordinate off) s
  have coords := coordinate_effect s off live
  have table := coords.saved .r15 (by decide) (by decide) (by decide) (by decide)
  have control : ∀ state, dataEvents [errorStatus, reject rejectAt] state = some [] := by
    intro state
    rfl
  rw [rangeCheck, dataEvents_append, load_observations _ _ live, dataEvents_append,
    compare_observations decoded (coords.live.trans live), table, control]
  rfl

theorem coordinate_replay {base : Val} {a : Authority} {s : Cpu} (second : Bool)
    (site : s.rip = base + BitVec.ofNat 64 (checkOffset second)) (live : s.ms = none)
    (rejectAt : canonical (s.rip + 66#64 + rejectionOffset second) = true)
    (image : loaded frameImage base s) (fetch : CodeAuthority frameImage base a)
    (data : ∀ region ∈ inputReads (s.regs.get .rbp) (inputOffset second) ++ modulusReads (s.regs.get .r15),
      DataPermitted a region) :
    ∃ events, Replay decodeChunk frameImage base a s (rangeCheck (inputOffset second) (rejectionOffset second)) events
      (execute (rangeCheck (inputOffset second) (rejectionOffset second)) s) :=
  path_replay (coordinate_checked second) site image fetch
    (data_grants_of_events (coordinate_observations s _ _ live) data)
    (read_and_check s _ _ live rejectAt).live

end Crypto.P256.PointLoad.X86_64
