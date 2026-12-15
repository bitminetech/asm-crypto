import Proofs.Secp256k1LiftX.X86Dispatch
import Proofs.Poly1305.X86BlocksFrameAccess

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted dataEvents dataEvents_append data_grants_of_events
  pushData push_observations localAccesses execute_append DataGrants)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Secp256k1.ModPow.X86_64 (checked_access)
open Crypto.ChaCha20.X86_64 (fromReg)

private theorem tag_events (s : Cpu) :
    dataEvents testTag s = some [⟨false, s.regs.get .rbp, 1⟩] := by
  have read : localAccesses s tagRead = some [⟨false, s.regs.get .rbp, 1⟩] := by
    simp [tagRead, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  simp only [testTag, dataEvents, read, Option.bind_some]
  rfl

theorem Invocation.prologue_events {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    dataEvents prologue s = some (pushData saveSlots (s.regs.get .rsp) ++ [⟨false, s.regs.get .rdi, 1⟩]) := by
  have enterEvents : dataEvents enter s = some (pushData saveSlots (s.regs.get .rsp)) := by
    unfold enter Crypto.Poly1305.X86_64.callerEnter
    rw [dataEvents_append, push_observations _ _ c.live]
    rfl
  have setupEvents : ∀ state, dataEvents setup state = some [] := fun _ => rfl
  have key : (execute setup (execute enter s)).regs.get .rbp = s.regs.get .rdi :=
    c.config.input.trans c.saved.input
  rw [prologue,dataEvents_append,dataEvents_append,enterEvents,setupEvents,execute_append,tag_events,key]
  rfl

theorem Invocation.start_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    DataGrants a prologue s := by
  apply data_grants_of_events c.prologue_events
  intro access member
  rcases List.mem_append.mp member with left | right
  · let positions : List Nat := [456,448,440,432,424,416]
    have actual : pushData saveSlots (s.regs.get .rsp) =
        positions.map (fun offset => ⟨true, (stackBuffer s).base + BitVec.ofNat 64 offset, 8⟩) := by
      simp [positions,pushData,saveSlots,Crypto.Poly1305.X86_64.writeWord,stackBuffer,stackRegion,
        BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceAdd]
    rw [actual] at left
    obtain ⟨offset,inside,rfl⟩ := List.mem_map.mp left
    have bounded : ∀ k ∈ positions, k + 8 ≤ 464 := by decide +kernel
    exact checked_access true c.stackWrite.extent c.stackWrite.write offset 8 (bounded offset inside)
  · obtain rfl := List.mem_singleton.mp right
    simpa [inputBuffer] using checked_access (a := a) false c.input.extent c.input.read 0 1 (by decide : 1 ≤ 33)

def startTrace (s : Cpu) := parentTrace prologue s

theorem Invocation.start_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    LinkedReplay (family base) a s (startTrace s) (dispatch s) := by
  have pc : s.rip = base + BitVec.ofNat 64 0 := by rw [c.pc]; simp
  exact c.block (.nil _) prologue_checked pc c.start_grants c.dispatched.regs.live

end Crypto.Secp256k1.LiftX.X86_64
