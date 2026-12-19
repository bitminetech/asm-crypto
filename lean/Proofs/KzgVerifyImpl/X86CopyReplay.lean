import Proofs.KzgVerifyImpl.X86SetupReplay
import Proofs.BlsSkToPk.X86CopyPermissions

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyImpl.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes copySequence)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)


open Crypto.BlsG1Mul.Standard.X86_64 (copy_one_grants copy_one_public parentTrace observes_eq)
open Crypto.BlsSkToPk.X86_64 (WordGrants xy_permissions)

private def plain (i : Instr) : Bool :=
  match i.op with
  | .mov .. | .lea .. => true
  | _ => false

private theorem plain_checked (c : Chunk) : c.ops.all plain = true := by
  cases c <;> decide +kernel

private theorem same_access (i : Instr) (h : plain i = true) (s : Cpu) :
    Crypto.BlsFpNeg.X86_64.localAccesses s i = Crypto.Poly1305.X86_64.localAccesses s i := by
  unfold plain at h
  split at h <;> simp_all [Crypto.BlsFpNeg.X86_64.localAccesses]

private theorem plain_replay (ops : List Instr) (check : ops.all plain = true)
    (a : Authority) (s : Cpu) (g : Crypto.Poly1305.X86_64.DataGrants a ops s) :
    DataGrants a ops s ∧ observations ops s = parentTrace ops s := by
  induction ops generalizing s with
  | nil => exact ⟨trivial,rfl⟩
  | cons i ops ih =>
    rw [List.all_cons,Bool.and_eq_true] at check
    rw [Crypto.Poly1305.X86_64.DataGrants] at g
    obtain ⟨rest,trace⟩ := ih check.2 (step i s) g.2
    rw [DataGrants,observations,parentTrace,observes_eq,same_access i check.1,trace]
    exact ⟨⟨g.1,rest⟩,rfl⟩

structure CopyReady (c : Chunk) (a : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  source : (⟨s.regs.get .rcx,8*c.words⟩ : Region).Valid
  target : (⟨s.regs.get .rdx,c.targetBytes⟩ : Region).Valid
  apart : (⟨s.regs.get .rdx,c.targetBytes⟩ : Region).Disjoint ⟨s.regs.get .rcx,8*c.words⟩
  grants : WordGrants a (s.regs.get .rcx) (s.regs.get .rdx) c.words

theorem block_linked {fast : Bool} {base : Val} {a : Authority} (c : Chunk) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 c.body)
    (image : loaded (bytes fast) base s) (code : CodeAuthority (bytes fast) base a)
    (h : CopyReady c a s) :
    LinkedReplay (profileWrapperFamily fast base) a s (parentTrace c.ops s) (block c s) := by
  have grants : Crypto.Poly1305.X86_64.DataGrants a c.ops s := by
    cases c
    · rw [words_code.1]
      exact (xy_permissions 18 s a h.live h.grants).1
    · rw [words_code.2.1]
      exact (xy_permissions 12 s a h.live h.grants).1
    · rw [words_code.2.2]
      exact copy_one_grants s a h.live h.source h.target h.apart
        (fun i => (h.grants i.val i.isLt).1) (fun i => (h.grants i.val i.isLt).2) 6 le_rfl
    · rw [show Chunk.h.ops = copySequence 24 from twist_code]
      exact (xy_permissions 24 s a h.live h.grants).1
    · rw [show Chunk.realH.ops = Crypto.BlsG1Mul.Standard.X86_64.copyOne 6 by rfl]
      exact copy_one_grants s a h.live h.source h.target h.apart
        (fun i => (h.grants i.val i.isLt).1) (fun i => (h.grants i.val i.isLt).2) 6 le_rfl
    · rw [show Chunk.q.ops = copySequence 24 from twist_code]
      exact (xy_permissions 24 s a h.live h.grants).1
    · rw [show Chunk.realQ.ops = Crypto.BlsG1Mul.Standard.X86_64.copyOne 6 by rfl]
      exact copy_one_grants s a h.live h.source h.target h.apart
        (fun i => (h.grants i.val i.isLt).1) (fun i => (h.grants i.val i.isLt).2) 6 le_rfl
  obtain ⟨data,seen⟩ := plain_replay c.ops (plain_checked c) a s grants
  have done := block_effect c s h.live h.source h.target h.apart
  obtain ⟨_,path⟩ := wrapper_replay_image (body_checked fast c) pc image code data done.live
  have linked := profile_wrapper_linked path
  rw [replay_observes path,seen] at linked
  exact linked

theorem block_public {a b : Authority} (c : Chunk) {s t : Cpu}
    (h : CopyReady c a s) (k : CopyReady c b t)
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx)
    (dst : s.regs.get .rdx = t.regs.get .rdx) : parentTrace c.ops s = parentTrace c.ops t := by
  cases c
  · rw [words_code.1,(xy_permissions 18 s a h.live h.grants).2,
      (xy_permissions 18 t b k.live k.grants).2,pc,src,dst]
  · rw [words_code.2.1,(xy_permissions 12 s a h.live h.grants).2,
      (xy_permissions 12 t b k.live k.grants).2,pc,src,dst]
  · rw [words_code.2.2]
    exact copy_one_public h.live k.live h.source k.source h.target k.target h.apart k.apart pc src dst 6 le_rfl

  · rw [show Chunk.h.ops = copySequence 24 from twist_code,(xy_permissions 24 s a h.live h.grants).2,
      (xy_permissions 24 t b k.live k.grants).2,pc,src,dst]
  · rw [show Chunk.realH.ops = Crypto.BlsG1Mul.Standard.X86_64.copyOne 6 by rfl]
    exact copy_one_public h.live k.live h.source k.source h.target k.target h.apart k.apart pc src dst 6 le_rfl

  · rw [show Chunk.q.ops = copySequence 24 from twist_code,(xy_permissions 24 s a h.live h.grants).2,
      (xy_permissions 24 t b k.live k.grants).2,pc,src,dst]
  · rw [show Chunk.realQ.ops = Crypto.BlsG1Mul.Standard.X86_64.copyOne 6 by rfl]
    exact copy_one_public h.live k.live h.source k.source h.target k.target h.apart k.apart pc src dst 6 le_rfl

#print axioms block_linked
#print axioms block_public

end Crypto.Kzg.VerifyImpl.X86_64
