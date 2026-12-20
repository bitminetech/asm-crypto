import Proofs.BlsFastAggregateVerifyCached.X86PublishGrants

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Publish

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.X86_64 (Steady src dst keyTested key_test copyWord keyMove key_move storeStatus tag_effect copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)


open Crypto.BlsKeyCacheFill.X86_64 (word_grant CopyRights copies_grants copies_public keyHead key_head)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

open Crypto.BlsG1Add.Standard.X86_64 (WriteWord)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {a : Authority} {base : Val} {fast : Bool}

theorem commit_path (s : Cpu) (code : loaded (instructions fast) base s)
    (rights : CodeAuthority (instructions fast) base a) (site : s.rip = base+557#64)
    (live : s.ms = none) (bad : canonical (base+849#64) = true) (done : canonical (base+861#64) = true)
    (rejected : canonical (base+1006#64) = true)
    (access : StoreAccess a s) (key : Buffers (s.regs.get .r15+8#64) (s.regs.get .r14) 6)
    (point : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp + 144#64) 12) :
    LinkedReplay (profileWrapperFamily fast base) a s (commitTrace s) (commit s) := by
  obtain ⟨h,_,p⟩ := key_step s live (by rw [site,BitVec.add_assoc];exact bad) key
  have ok := h.live.trans live
  have path : LinkedReplay (profileWrapperFamily fast base) a s (parentTrace copyKey s) (taggedKey s) :=
    fragment_replay (fragments fast).1 site code rights (key_grants s live key access.key) ok
  have tag : WriteWord a ((taggedKey s).regs.get .r15) := by rw [h.entry];exact access.tag
  have nextCode : loaded (instructions fast) base (taggedKey s) := by
    exact path.keeps_code ⟨rights.code,rights.separate⟩ code
  by_cases valid : s.regs.get .rax = 0#64
  · rw [commitTrace,commit,if_pos valid,if_pos valid]
    rw [if_pos valid,site,BitVec.add_assoc] at p
    have b : Buffers ((taggedKey s).regs.get .r15+56#64) ((taggedKey s).regs.get .rsp + 144#64) 12 := by
      rw [h.entry,h.stack];exact point
    have last := (point_step (taggedKey s) ok (by rw [p,BitVec.add_assoc];exact done) b).1
    exact path.append (fragment_replay (fragments fast).2.1 p nextCode rights
      (point_grants _ ok b (by rw [h.entry,h.stack];exact access.point) tag) (last.live.trans ok))
  · rw [commitTrace,commit,if_neg valid,if_neg valid]
    rw [if_neg valid,site,BitVec.add_assoc] at p
    have last := (bad_tag (taggedKey s) ok (by rw [p,BitVec.add_assoc];exact rejected)).1
    exact path.append (fragment_replay (fragments fast).2.2 p nextCode rights
      (bad_grants _ tag) (last.live.trans ok))

#print axioms commit_path

end Crypto.BlsFastAggregateVerifyCached.X86_64.Publish
