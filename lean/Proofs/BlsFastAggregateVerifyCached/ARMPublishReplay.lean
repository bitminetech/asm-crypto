import Proofs.BlsFastAggregateVerifyCached.ARMPublishEffect
import Proofs.BlsFastAggregateVerifyCached.ARMHitJump

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Publish

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.ARM64 (copyPair pairSource pairTarget copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)


open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsKeyCacheFill (Request)
open Crypto.Baseline (Address)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses DataAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

variable {s : State} {base : Address} {r : Request} {i : Nat} {f : Stack}

theorem fragments : checkStraightLine program 420 branch = true ∧
    checkStraightLine program 428 copyPoint = true ∧ checkStraightLine program 488 storeEntry = true := by
  decide +kernel

theorem segment {base : Address} {s : State} {off : Nat} {ops : List Instr}
    (decoded : checkStraightLine program off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, native⟩ := fragment_replay decoded pc loaded live
  exact replay_observes native ▸ replay_linked (imageAt := imageAt base) (routine := .wrapper) native
    (checkStraightLine_permitted decoded)

def commitTrace (s : State) :=
  (decodedEvents branch s ++ if s.readReg64 .x0 = 0#64 then decodedEvents copyPoint (afterBranch s) else [])
    ++ decodedEvents storeEntry (beforeKey s)

theorem commit_path (room : WriteRooms r i f) (a : Located r i s) (sp : s.sp = f.body)
    (access : Access r i f s.mem) (site : s.pc = base+420#64)
    (code : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (commitTrace s) (commit s) := by
  obtain ⟨h,m,p,_⟩ := checked_branch s
  have first : LinkedExecution (imageAt base) s (decodedEvents branch s) (afterBranch s) :=
    segment fragments.1 site code (h.live.trans live)
  have middle :
      LinkedExecution (imageAt base) s (decodedEvents branch s ++
        if s.readReg64 .x0 = 0#64 then decodedEvents copyPoint (afterBranch s) else []) (beforeKey s) ∧
      (beforeKey s).pc = base+488#64 := by
    by_cases valid : s.readReg64 .x0 = 0#64
    · rw [beforeKey,if_pos valid,if_pos valid]
      rw [if_pos valid] at p
      have z := a.keep h
      obtain ⟨k,_,q,_⟩ := point_step (afterBranch s)
        (by rw [afterBranch,z.entry,h.stack,sp];exact room.point) (by rw [afterBranch,z.entry,h.stack,sp,m];exact access.point)
      have start : (afterBranch s).pc = base+428#64 := by rw [afterBranch,p,site,BitVec.add_assoc];rfl
      refine ⟨first.append (segment fragments.2.1 start (first.keeps_code code)
        (k.live.trans (h.live.trans live))),?_⟩
      rw [q,start,BitVec.add_assoc];rfl
    · rw [beforeKey,if_neg valid,if_neg valid,List.append_nil]
      rw [if_neg valid] at p
      refine ⟨first,?_⟩
      rw [afterBranch,p,site,BitVec.add_assoc];rfl
  have last := (commit_effect room a sp access).1
  exact middle.1.append (segment fragments.2.2 middle.2
    (middle.1.keeps_code code) (last.live.trans live))

#print axioms fragments
#print axioms segment
#print axioms commit_path

end Crypto.BlsFastAggregateVerifyCached.ARM64.Publish
