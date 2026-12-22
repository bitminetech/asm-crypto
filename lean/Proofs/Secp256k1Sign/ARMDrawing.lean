import Proofs.Secp256k1Sign.ARMBlocks

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open SignImage.ARM64 (instructions)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)

set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

private theorem replay_piece {os base s off ops}
    (ok : checkStraightLine (routineImage (instructions os)) off ops = true)
    (pc : State.pc s = base + BitVec.ofNat 64 off)
    (code : (program os base ()).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (program os base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨_,path⟩ := fragment_replay ok pc code live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program os base) (routine := ()) path (checkStraightLine_permitted ok)

open Crypto.ARM64.Linked (PureOperation)
open ECDH.ARM64 (Reads)

theorem mark_pure : PureOperation mark where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; exact (mark_effect s).memory
  projects := by
    intro s
    cases c : s.pstate.c <;>
      simp [Crypto.ChaCha20.ARM64.execute,mark,execInstWithSvc,execCondCompare,
        ConditionHolds,evalAddSub,Crypto.ARM64.Imported.CPUProjection,Crypto.ARM64.Imported.CPUOverlay,
        State.setMem,State.setPState,State.advancePC,State.readReg,State.readReg64,c]
  keepsPlatform := by
    intro s
    cases c : s.pstate.c <;>
      simp [Crypto.ChaCha20.ARM64.execute,mark,execInstWithSvc,execCondCompare,
        ConditionHolds,evalAddSub,Crypto.ARM64.Imported.GlobalTail,Crypto.ARM64.Imported.CPUOverlay,
        State.setPState,State.advancePC,c]

private theorem single {os base s off op}
    (pc : State.pc s = base + BitVec.ofNat 64 off)
    (fits : off < 2^64)
    (code : (program os base ()).CodeLoaded s.mem)
    (decoded : Crypto.Poly1305.ARM64.decodeAt (routineImage (instructions os)) off = some op)
    (allowed : PureOperation op)
    (live : s.status = .Running) (next : (runDecoded [op] s).status = .Running) :
    LinkedExecution (program os base) s (decodedEvents [op] s) (runDecoded [op] s) := by
  have fetched : (program os base ()).fetch s.pc = some op := by
    have rel : (s.pc - base).toNat = off := by
      rw [pc,Crypto.ARM64.Imported.address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    change (((program os base ()).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [rel]
    exact decoded
  exact .step (routine := ()) (.pure allowed) live fetched
    (Crypto.ARM64.Imported.loaded_fetch_of_fetch code fetched) (.nil _ next)

theorem mark_replay {os base s} (pc : s.pc = base + 0x348#64) (live : s.status = .Running)
    (code : (program os base ()).CodeLoaded s.mem) :
    LinkedExecution (program os base) s (decodedEvents [mark] s) (runDecoded [mark] s) :=
  single (off := 0x348) pc (by decide) code (mark_checked os) mark_pure live
    ((mark_effect s).live.trans live)

def drawHead := ([pointToV] ++ loadInput .nonce) ++ check
def drawCode := (drawHead ++ [mark]) ++ mask

theorem drawHead_bytes (os) : span os 194 16 = drawHead := by cases os <;> decide +kernel
theorem drawMask_bytes (os) : span os 211 5 = mask := by cases os <;> decide +kernel

private theorem draw_ready (s : State) (h : Ready s) (v : Reads s.mem (s.sp + 88#64)) :
    let t := runDecoded ([pointToV] ++ loadInput .nonce) s
    Ready t ∧ t.pc = s.pc + 28#64 ∧ t.sp = s.sp ∧ loadAt t = loadAt s := by
  have p : (pointing s).readReg64 Source.nonce.base = s.sp + 88#64 := by
    simp (config := {decide := true}) [pointing, Source.base, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  have n : loadAt (loaded .nonce (pointing s)) = loadAt s := by
    rw [loaded_order]
    simp (config := {decide := true}) [loadAt, pointing, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  simp only [run_append, point_effect, load_effect .nonce _ (show Reads (pointing s).mem
    ((pointing s).readReg64 Source.nonce.base) by rw [p]; exact v)]
  refine ⟨⟨h.live, by rw [n]; exact h.readable, by rw [n]; exact h.table⟩, ?_, rfl, n⟩
  change s.pc + 4#64 + 24#64 = _
  rw [BitVec.add_assoc]; rfl

attribute [local irreducible] runDecoded decodedEvents

theorem draw_replay {os base s} (pc : s.pc = base + 0x308#64)
    (code : (program os base ()).CodeLoaded s.mem) (h : Ready s) (v : Reads s.mem (s.sp + 88#64)) :
    LinkedExecution (program os base) s (decodedEvents drawCode s) (runDecoded drawCode s) := by
  obtain ⟨r,p,_,_⟩ := draw_ready s h v
  have cmp := check_effect _ r.readable r.table
  have head : (runDecoded drawHead s).status = .Running := by
    rw [drawHead,run_append]; exact cmp.live.trans r.live
  have u : (runDecoded drawHead s).pc = base + 0x348#64 := by
    rw [drawHead,run_append,cmp.pc,p,pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have first := replay_piece (block_checked os (off := 0x308) (by decide +kernel)
    (drawHead_bytes os)) pc code head
  have mid := first.append (mark_replay u head (first.keeps_code code))
  have m := mark_effect (runDecoded drawHead s)
  have live := m.live.trans head
  have q : (runDecoded [mark] (runDecoded drawHead s)).pc = base + 0x34c#64 := by
    rw [m.pc,u,BitVec.add_assoc]; rfl
  have last := replay_piece (block_checked os (off := 0x34c) (by decide +kernel)
    (drawMask_bytes os)) q (mid.keeps_code code) ((mask_effect _).live.trans live)
  simp only [drawCode,run_append,decodedEvents_append]
  exact mid.append last

end Crypto.Secp256k1.Sign.ARM64
