import Proofs.P256PointLoad.X86Frame
import Proofs.P256PointLoad.X86Paths
import Proofs.Poly1305.X86BlocksFrameAccess

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted loaded
  dataEvents dataEvents_append data_grants_of_events pushData popData push_observations return_observations
  localAccesses)
open Crypto.HMACSHA256.X86_64 (saveCode saveSlots returnSlots enteredFrame entered_frame_register
  entered_frame_live restoredState return_run restored_live)
open Crypto.X86_64.FieldReplay (Replay)

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem prologue_checked : checkPath 0 (enter ++ setup ++ testTag) = true := by decide +kernel

theorem epilogue_checked : checkPath 494 leave = true := by decide +kernel

private theorem tag_events (s : Cpu) :
    dataEvents testTag s = some [⟨false, s.regs.get .rbp, 1⟩] := by
  have read : localAccesses s tagCompare = some [⟨false, s.regs.get .rbp, 1⟩] := by
    simp [tagCompare, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  simp only [testTag, dataEvents, read, Option.bind_some]
  rfl

theorem prologue_events (s : Cpu) (live : s.ms = none) :
    dataEvents (enter ++ setup ++ testTag) s =
      some (pushData saveSlots (s.regs.get .rsp) ++ [⟨false, s.regs.get .rdi, 1⟩]) := by
  have enterEvents : dataEvents enter s = some (pushData saveSlots (s.regs.get .rsp)) := by
    unfold enter saveCode
    rw [dataEvents_append, push_observations _ _ live]
    rfl
  have setupEvents : ∀ state, dataEvents setup state = some [] := fun _ => rfl
  have key : (execute setup (execute enter s)).regs.get .rbp = s.regs.get .rdi := by
    rw [save_effect s live, (setup_effect (enteredFrame .finish s) ((entered_frame_live _ s).trans live)).input]
    exact entered_frame_register .finish s .rdi (by decide)
  rw [dataEvents_append, dataEvents_append, enterEvents, setupEvents,
    Crypto.Poly1305.X86_64.execute_append, tag_events, key]
  rfl

theorem prologue_replay {base : Val} {a : Authority} {s : Cpu} (pc : s.rip = base) (live : s.ms = none)
    (code : loaded frameImage base s) (fetch : CodeAuthority frameImage base a)
    (tagSeparate : 48 ≤ (s.regs.get .rdi - Crypto.HMACSHA256.X86_64.savedBase s).toNat)
    (reject : canonical (s.rip + 494#64) = true)
    (stack : ∀ event ∈ pushData saveSlots (s.regs.get .rsp), DataPermitted a event)
    (key : DataPermitted a ⟨false, s.regs.get .rdi, 1⟩) :
    ∃ events, Replay decodeChunk frameImage base a s (enter ++ setup ++ testTag) events (tagDispatch s) := by
  have cpu := tag_dispatch_effect s live tagSeparate reject
  apply path_replay prologue_checked (by simpa using pc) code fetch _ cpu.live
  apply data_grants_of_events (prologue_events _ live)
  intro event present
  rcases List.mem_append.mp present with spill | read
  · exact stack event spill
  · exact (List.mem_singleton.mp read).symm ▸ key

theorem epilogue_replay {base : Val} {a : Authority} {s : Cpu} (pc : s.rip = base + 494#64)
    (live : s.ms = none) (code : loaded frameImage base s) (fetch : CodeAuthority frameImage base a)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 136#64 + 48#64)) = true)
    (stack : ∀ event ∈ popData returnSlots (s.regs.get .rsp + 136#64), DataPermitted a event) :
    ∃ events, Replay decodeChunk frameImage base a s leave events (execute leave s) := by
  have restored : execute leave s = restoredState s 136#64 7 := return_run s 136#64 7 live target
  have ready : (execute leave s).ms = none := by rw [restored, restored_live]; exact live
  exact path_replay epilogue_checked pc code fetch
    (data_grants_of_events (return_observations s 136#64 7 live) stack) ready

end Crypto.P256.PointLoad.X86_64
