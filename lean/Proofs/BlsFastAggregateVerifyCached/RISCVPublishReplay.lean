import Proofs.BlsFastAggregateVerifyCached.RISCVPublishFragments

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish

open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants runDecoded observations_length)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.BlsCoreVerifyPoint.RISCV64 (cycleEvents cycle_effect prefix_facts Grants
  word_copy_grants copyCycle Chunk scalar block_public cycle_length)
open Crypto.BlsKeyCacheFill (Word Buffers)
open Crypto.BlsKeyCacheFill.RISCV64 (keyStart)
open Crypto.X25519.Invert.RISCV64 (execute)

def Read (s : CPU) (p : Word) (n : Nat) := ∀ i < n,
  (Access.read (p+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

def Write (s : CPU) (p : Word) (n : Nat) := ∀ i < n,
  (Access.write (p+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

variable {base : Addr}

def keyTrace (s : CPU) := (observations prepareKey s ++ cycleEvents (execute keyStart s) 6) ++
  observations testResult (keyMove s)

theorem key_path (s : CPU) (code : CodeLoadedAt base s)
    (exec : CodeGrants riscvInstructions base s) (site : s.pc = base+274#64)
    (buf : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6)
    (read : Read s (s.reg 25#5) 6) (write : Write s (s.reg 26#5+8#64) 6) :
    Replay base s (keyTrace s) (taggedKey s) := by
  let u := execute keyStart s
  have first : Replay base s (observations prepareKey s) u := by
    rw [show u = runDecoded prepareKey s from (prepare_key s).symm]
    exact fragment_replay fragments.1 site code exec ⟨rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨_,m,p,source,target,count,_⟩ := key_head s
  obtain ⟨image,grant⟩ := first.keeps_code code exec
  have middle : Replay base u (cycleEvents u 6) (keyMove s) :=
    copy_linked .one fragments.2.1 u (by rw [p,site,BitVec.add_assoc];rfl) image grant count
      (by intro j hj;rw [source,target,m];exact ⟨read j hj,write j hj⟩) 6 (by decide)
  have path := first.append middle
  obtain ⟨_,_,pc,_⟩ := key_move s buf
  have endAt : (keyMove s).pc = base+302#64 := by rw [pc,site,BitVec.add_assoc];rfl
  obtain ⟨loaded,granted⟩ := path.keeps_code code exec
  rw [taggedKey,← test_result]
  exact path.append (fragment_replay fragments.2.2.1 endAt loaded granted
    ⟨rfl,trivial⟩)

def pointTrace (s : CPU) := (observations preparePoint s ++ cycleEvents (execute pointStart s) 12) ++
  observations (finish true) (pointMove s)

theorem point_path (s : CPU) (code : CodeLoadedAt base s)
    (exec : CodeGrants riscvInstructions base s) (site : s.pc = base+306#64)
    (buf : Buffers (s.reg 26#5+56#64) (s.reg 2#5 + 144#64) 12)
    (read : Read s (s.reg 2#5 + 144#64) 12) (write : Write s (s.reg 26#5+56#64) 12) (writeTag : tagWrite s) :
    Replay base s (pointTrace s) (taggedPoint s) := by
  let u := execute pointStart s
  have first : Replay base s (observations preparePoint s) u := by
    rw [show u = runDecoded preparePoint s from (prepare_point s).symm]
    exact fragment_replay fragments.2.2.2.1 site code exec ⟨rfl,rfl,rfl,trivial⟩
  obtain ⟨_,m,p,source,target,count,_⟩ := point_head s
  obtain ⟨image,grant⟩ := first.keeps_code code exec
  have middle : Replay base u (cycleEvents u 12) (pointMove s) :=
    copy_linked .generator fragments.2.2.2.2.1 u (by rw [p,site,BitVec.add_assoc];rfl) image grant count
      (by intro j hj;rw [source,target,m];exact ⟨read j hj,write j hj⟩) 12 (by decide)
  have path := first.append middle
  obtain ⟨keep,_,pc,_⟩ := point_move s buf
  have endAt : (pointMove s).pc = base+334#64 := by rw [pc,site,BitVec.add_assoc];rfl
  obtain ⟨loaded,granted⟩ := path.keeps_code code exec
  rw [taggedPoint,← finish_valid]
  exact path.append (fragment_replay fragments.2.2.2.2.2.1 endAt loaded granted
    (tag_grant true _ (by unfold tagWrite;rw [keep.entry];exact path.granted _ writeTag)))
def commitTrace (s : CPU) := keyTrace s ++ if s.reg 10#5 = 0#64 then pointTrace (taggedKey s)
  else observations (finish false) (taggedKey s)

structure StoreAccess (s : CPU) : Prop where
  key : Read s (s.reg 25#5) 6
  storeKey : Write s (s.reg 26#5+8#64) 6
  point : Read s (s.reg 2#5 + 144#64) 12
  storePoint : Write s (s.reg 26#5+56#64) 12
  tag : tagWrite s

theorem commit_path (s : CPU) (code : CodeLoadedAt base s)
    (exec : CodeGrants riscvInstructions base s) (site : s.pc = base+274#64)
    (a : StoreAccess s)
    (key : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6)
    (point : Buffers (s.reg 26#5+56#64) (s.reg 2#5 + 144#64) 12) :
    Replay base s (commitTrace s) (commit s) := by
  have path := key_path s code exec site key a.key a.storeKey
  obtain ⟨h,_,p⟩ := key_step s key
  have tag : tagWrite (taggedKey s) := by
    unfold tagWrite;rw [h.entry];exact path.granted _ a.tag
  obtain ⟨image,grant⟩ := path.keeps_code code exec
  by_cases yes : s.reg 10#5 = 0#64
  · rw [commitTrace,commit,if_pos yes,if_pos yes]
    rw [if_pos yes,site,BitVec.add_assoc] at p
    exact path.append (point_path (taggedKey s) image grant p
      (by rw [h.entry,h.stack];exact point)
      (by rw [h.stack];exact fun i hi => path.granted _ (a.point i hi))
      (by rw [h.entry];exact fun i hi => path.granted _ (a.storePoint i hi)) tag)
  · rw [commitTrace,commit,if_neg yes,if_neg yes]
    rw [if_neg yes,site,BitVec.add_assoc] at p
    rw [← finish_invalid]
    exact path.append (fragment_replay fragments.2.2.2.2.2.2 p image grant (tag_grant false _ tag))

#print axioms key_path
#print axioms point_path
#print axioms commit_path

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish
