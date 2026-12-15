import Proofs.BlsKeyCacheFill.ARMCycle

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsEthAggregatePubkeys (Stack)
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {s origin : State} {r : Request} {i : Nat} {base : Word} {f : Stack}

def scanTrace (s : State) :=
  (decodedEvents checkEnd s ++ decodedEvents locate (tested s)) ++
    if tag (addressed s) = 0#64 then [] else decodedEvents compareKey (tagged (addressed s))

structure ReadAt (s : State) (r : Request) (i : Nat) : Prop where
  stride : s.mem.canRead (r.args.cache+8#64) 8 = true
  offset : s.mem.canRead (r.args.cache+16#64) 8 = true
  status : s.mem.canRead (r.slot i).base 8 = true
  stored : HasKey s.mem ((r.slot i).base+8#64)
  input : HasKey s.mem (r.input i).base

theorem scan_path (a : Registers r i s) (v : r.Valid) (hi : r.active i)
    (site : s.pc = base+72#64) (read : Request.read s.mem r.args = r)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running)
    (access : ReadAt s r i) :
    Scanned base r i s (scan s) ∧ LinkedExecution (imageAt base) s (scanTrace s) (scan s) := by
  have q := scan_effect a v hi site read access.stride access.offset access.status access.stored access.input
  obtain ⟨z,m,p,_,run⟩ := addressed_effect a v (lt_trans hi.2 v.stop_small) hi.2 read access.stride access.offset
  obtain ⟨h,_,pc⟩ := test_effect a v (lt_trans hi.2 v.stop_small)
  rw [if_pos hi.2] at pc
  have start : LinkedExecution (imageAt base) s (decodedEvents checkEnd s) (tested s) :=
    segment fragments.2.2.2.1 site code (h.live.trans live)
  obtain ⟨k,_,gate⟩ := tagged_effect (addressed s) (by rw [z.entry,m];exact access.status)
  have loc : runDecoded locate (tested s) = tagged (addressed s) := by
    rw [locate_bytes,run_append];rfl
  have path : LinkedExecution (imageAt base) (tested s) (decodedEvents locate (tested s)) (tagged (addressed s)) := by
    rw [← loc]
    exact segment fragments.2.2.2.2.1 (by rw [pc,site,BitVec.add_assoc];rfl)
      (start.keeps_code code) (by rw [loc]; exact k.live.trans (run.trans live))
  have prefixPath := start.append path
  refine ⟨q,?_⟩
  by_cases empty : tag (addressed s) = 0#64
  · rw [scanTrace,if_pos empty,List.append_nil,scan,probe,if_pos empty]
    exact prefixPath
  · rw [if_neg empty,p,site,BitVec.add_assoc,BitVec.add_assoc] at gate
    have more := q.live.trans live
    rw [scan,probe,if_neg empty] at more
    rw [scanTrace,if_neg empty,scan,probe,if_neg empty]
    exact prefixPath.append (segment fragments.2.2.2.2.2.1 gate (prefixPath.keeps_code code) more)

def launchTrace (s : State) := decodedEvents validateArgs s ++ Child.validate.events (prepare s)

theorem launch_path (site : s.pc = base+204#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (launchTrace s) (launch base s) := by
  obtain ⟨h,_,pc,_,_⟩ := prepare_effect s
  have callPC : (prepare s).pc = base + BitVec.ofNat 64 Child.validate.site := by
    rw [pc,site,BitVec.add_assoc];rfl
  have path := segment fragments.2.2.2.2.2.2.1 site code (h.live.trans live)
  exact path.append (Child.validate.replay callPC (path.keeps_code code) (h.live.trans live))

def commitTrace (s : State) :=
  (decodedEvents branch s ++ if s.readReg64 .x0 = 0#64 then decodedEvents copyPoint (afterBranch s) else [])
    ++ decodedEvents storeEntry (beforeKey s)

theorem commit_path (room : Space r i f) (a : InSlot r i s) (sp : s.sp = f.low)
    (access : Access r i f s.mem) (site : s.pc = base+216#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (commitTrace s) (commit s) := by
  obtain ⟨h,m,p,_⟩ := checked_branch s
  have first : LinkedExecution (imageAt base) s (decodedEvents branch s) (afterBranch s) :=
    segment fragments.2.2.2.2.2.2.2.2.1 site code (h.live.trans live)
  have middle :
      LinkedExecution (imageAt base) s (decodedEvents branch s ++
        if s.readReg64 .x0 = 0#64 then decodedEvents copyPoint (afterBranch s) else []) (beforeKey s) ∧
      (beforeKey s).pc = base+284#64 := by
    by_cases valid : s.readReg64 .x0 = 0#64
    · rw [beforeKey,if_pos valid,if_pos valid]
      rw [if_pos valid] at p
      have z := a.keep h
      obtain ⟨k,_,q,_⟩ := point_step (afterBranch s)
        (by rw [afterBranch,z.entry,h.stack,sp];exact room.point) (by rw [afterBranch,z.entry,h.stack,sp,m];exact access.point)
      have start : (afterBranch s).pc = base+224#64 := by rw [afterBranch,p,site,BitVec.add_assoc];rfl
      refine ⟨first.append (segment fragments.2.2.2.2.2.2.2.2.2.1 start (first.keeps_code code)
        (k.live.trans (h.live.trans live))),?_⟩
      rw [q,start,BitVec.add_assoc];rfl
    · rw [beforeKey,if_neg valid,if_neg valid,List.append_nil]
      rw [if_neg valid] at p
      refine ⟨first,?_⟩
      rw [afterBranch,p,site,BitVec.add_assoc];rfl
  have last := (commit_effect room a sp access).1
  exact middle.1.append (segment fragments.2.2.2.2.2.2.2.2.2.2.1 middle.2
    (middle.1.keeps_code code) (last.live.trans live))

theorem next_path (site : s.pc = base+320#64) (code : (wrapper base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents iterate s) (next s) := by
  apply segment fragments.2.2.2.2.2.2.2.2.2.2.2.1 site code
  rw [iterate_effect];exact live

end Crypto.BlsKeyCacheFill.ARM64
