import Proofs.Secp256k1Sign.X86ExitAccess

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace trace_append)

set_option maxRecDepth 23000
set_option maxHeartbeats 3300000
attribute [local irreducible] runOps parentTrace

private theorem access_preserved {a : Authority} {s t : Cpu} (h : ExitAccess a s)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (pool : t.regs.get .r15 = s.regs.get .r15)
    (out : t.regs.get .r14 = s.regs.get .r14) : ExitAccess a t := by
  constructor <;> simp only [sp,pool,out]
  · exact h.rx
  · exact h.ry
  · exact h.pool
  · exact h.wx
  · exact h.wy

theorem dispatch_replay {os base s a rights} (h : AtExit a s) (pc : s.rip = base + 0x7b6#64)
    (code : BoundCode os base rights s) (access : ExitAccess rights s) :
    LinkedReplay (family os base) rights s (parentTrace (dispatch a) s) (runOps (dispatch a) s) := by
  have headLive := (exhaustion_effect s a.full h.selected h.writes.live h.target).live
  have front := fragment_replay (exhaustion_checked os) pc code.loaded code.rights (exhaustion_data _ s) headLive
  unfold dispatch
  by_cases full : a.full = true
  · rw [if_pos full]
    have u := check_exit h full
    have v := recover_exit h full
    have p : (checked s).rip = base + 0x7c4#64 := by rw [u.pc,pc,BitVec.add_assoc]; rfl
    have loaded := front.keeps_code ⟨code.rights.code,code.rights.separate⟩ code.loaded
    have read := recovery_grants (access_preserved access u.sp u.pool u.out) u.writes.live
    have mid := fragment_replay (recovery_checked os) p loaded code.rights read v.writes.live
    have both := front.append mid
    by_cases lt : a.x.toNat < order
    · have q : (recovered s).rip = base + 0x80a#64 := by rw [v.pc,if_pos lt,pc,BitVec.add_assoc]; rfl
      have image := both.keeps_code ⟨code.rights.code,code.rights.separate⟩ code.loaded
      have writes := success_grants (access_preserved access v.sp v.pool v.out) v.writes
      have last := fragment_replay (success_checked os) q image code.rights writes (success_effect _ v.writes).live
      simp only [if_pos lt,trace_append,execute_append]
      exact both.append last
    · rw [if_neg lt,trace_append,execute_append]
      exact both
  · rw [if_neg full]; exact front

theorem linked_exit_pair {os base s t a b left right} (hs : AtExit a s) (ht : AtExit b t)
    (ps : s.rip = base + 0x7b6#64) (pt : t.rip = base + 0x7b6#64)
    (ls : BoundCode os base left s) (lt : BoundCode os base right t)
    (vs : ExitAccess left s) (vt : ExitAccess right t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15)
    (out : s.regs.get .r14 = t.regs.get .r14)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    ∃ events, LinkedReplay (family os base) left s events (runOps (dispatch a) s) ∧
      LinkedReplay (family os base) right t events (runOps (dispatch b) t) ∧
      Done a s (runOps (dispatch a) s) ∧ Done b t (runOps (dispatch b) t) := by
  have x := dispatch_replay hs ps ls vs
  have y := dispatch_replay ht pt lt vt
  rw [(dispatch_public hs ht (ps.trans pt.symm) sp pool out same).2] at x
  exact ⟨_,x,y,dispatch_effect hs,dispatch_effect ht⟩

end Crypto.Secp256k1.Sign.X86_64
