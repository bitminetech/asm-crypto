import Proofs.BlsKeyCacheFill.X86CompareRights

namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (DataGrants localAccesses CodeAuthority data_grants_append execute_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parent_trace_append)
open Crypto.X86_64 (byteView)

variable {s : Cpu} {a : Authority} {base : Val}

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

variable {r : Request} {i : Nat}

structure ReadAt (a : Authority) (r : Request) (i : Nat) : Prop where
  stride : ReadWord a (r.args.cache+8#64)
  offset : ReadWord a (r.args.cache+16#64)
  status : ReadWord a (r.slot i).base
  stored : ∀ j : Fin 6, ReadWord a ((r.slot i).base + (BitVec.ofNat 64 (8 * j.val)+8#64))
  input : ∀ j : Fin 6, ReadWord a ((r.input i).base + BitVec.ofNat 64 (8 * j.val))

def scanTrace (s : Cpu) :=
  (parentTrace checkEnd s ++ parentTrace locate (tested s)) ++
    if tag (addressed s) = 0#64 then [] else parentTrace compareKey (tagged (addressed s))

theorem scan_path (regs : Registers r i s) (v : r.Valid) (hi : r.active i)
    (site : s.rip = base+47#64) (read : Request.read (byteView s.mem) r.args = r)
    (live : s.ms = none) (code : loaded instructions base s)
    (rights : CodeAuthority instructions base a) (access : ReadAt a r i)
    (quit : canonical (base+480#64) = true) (reject : canonical (base+165#64) = true)
    (again : canonical (base+472#64) = true) :
    Scanned base r i s (scan s) ∧ LinkedReplay (mainFamily base) a s (scanTrace s) (scan s) := by
  have q := scan_effect regs v hi site read live quit reject again
  have target : canonical (s.rip+433#64) = true := by rw [site,BitVec.add_assoc];exact quit
  obtain ⟨z,m,p,_,run⟩ := addressed_effect regs v (lt_trans hi.2 v.stop_small) hi.2 read live target
  obtain ⟨h,_,pc⟩ := test_effect regs v (lt_trans hi.2 v.stop_small) live target
  rw [if_pos hi.2] at pc
  have start : LinkedReplay (mainFamily base) a s (parentTrace checkEnd s) (tested s) :=
    fragment_replay fragments.2.2.2.1 site code rights
      (by rw [bounds_bytes.2.2.2];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) (h.live.trans live)
  obtain ⟨k,_,gate⟩ := tagged_effect (addressed s) (run.trans live)
    (by rw [p,site,BitVec.add_assoc,BitVec.add_assoc];exact reject)
  have loc : execute locate (tested s) = tagged (addressed s) := by rw [locate_bytes,execute_append];rfl
  have grant : DataGrants a locate (tested s) := by
    rw [locate_bytes,data_grants_append]
    refine ⟨address_grants _ (h.live.trans live) ?_ ?_,status_grants _ ?_⟩
    · rw [h.cache,regs.cache];exact access.stride
    · rw [h.cache,regs.cache];exact access.offset
    · change ReadWord a ((addressed s).regs.get .r15)
      rw [z.entry];exact access.status
  have path : LinkedReplay (mainFamily base) a (tested s) (parentTrace locate (tested s)) (tagged (addressed s)) := by
    rw [←loc]
    exact fragment_replay fragments.2.2.2.2.1 (by rw [pc,site,BitVec.add_assoc];rfl)
      (start.keeps_code ⟨rights.code,rights.separate⟩ code) rights grant
      (by rw [loc];exact k.live.trans (run.trans live))
  have pre := start.append path
  refine ⟨q,?_⟩
  by_cases empty : tag (addressed s) = 0#64
  · rw [scanTrace,if_pos empty,List.append_nil,scan,probe,if_pos empty];exact pre
  · rw [if_neg empty,p,site,BitVec.add_assoc,BitVec.add_assoc] at gate
    rw [scanTrace,if_neg empty,scan,probe,if_neg empty]
    have more := q.live.trans live
    rw [scan,probe,if_neg empty] at more
    have w : ComparisonAccess a (tagged (addressed s)) := by
      constructor
      · rw [k.entry,z.entry];exact access.stored
      · rw [k.key,z.key];exact access.input
    exact pre.append (fragment_replay fragments.2.2.2.2.2.1 gate
      (pre.keeps_code ⟨rights.code,rights.separate⟩ code) rights
      (comparison_grants _ (k.live.trans (run.trans live)) w) more)

def launchTrace (s : Cpu) := parentTrace validateArgs s ++ Child.validate.events (prepare s)

theorem launch_path (site : s.rip = base+165#64) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (target : canonical (Child.validate.receiver base) = true)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (mainFamily base) a s (launchTrace s) (launch base s) := by
  obtain ⟨h,_,pc,_,_⟩ := prepare_effect s live
  have callPC : (prepare s).rip = base + BitVec.ofNat 64 Child.validate.site := by
    rw [pc,site,BitVec.add_assoc];rfl
  have path : LinkedReplay (mainFamily base) a s (parentTrace validateArgs s) (prepare s) :=
    fragment_replay fragments.2.2.2.2.2.2.1 site code rights
      (by rw [validateArgs_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) (h.live.trans live)
  exact path.append (Child.validate.replay callPC (h.live.trans live) target
    (path.keeps_code ⟨rights.code,rights.separate⟩ code) rights (by rw [h.stack];exact write))

theorem next_path (site : s.rip = base+472#64) (code : loaded instructions base s)
    (rights : CodeAuthority instructions base a) (live : s.ms = none)
    (target : canonical (base+47#64) = true) :
    LinkedReplay (mainFamily base) a s (parentTrace iterate s) (next s) := by
  refine fragment_replay fragments.2.2.2.2.2.2.2.2.2.2.2.1 site code rights ?_ ?_
  · rw [store_bytes.2.2.2];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · rw [iterate_effect s live (by rw [site,BitVec.sub_eq_add_neg,BitVec.add_assoc];exact target)]
    exact live

end Crypto.BlsKeyCacheFill.X86_64
