import Proofs.Ed25519ScalarReduce.X86PublicProducts

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

open X86 Crypto.Baseline
open Crypto.AES128CTR.X86_64 (PublicRegisters)
open Crypto.Ed25519.ScalarAdd.X86_64 (addressRegisters operands_checked)
open Crypto.X86_64.LocalReplay (observe)

attribute [local irreducible] beforeSum afterUpper

theorem sum_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ab : SumBounds base a.cpu) (bb : SumBounds base b.cpu) :
    observe Crypto.Ed25519.ScalarAdd.X86_64.code (sumEntry base a.cpu) =
      observe Crypto.Ed25519.ScalarAdd.X86_64.code (sumEntry base b.cpu) := by
  obtain ⟨_, aPath, aArgs⟩ := a.sum_entry_path
  obtain ⟨_, bPath, bArgs⟩ := b.sum_entry_path
  let ac := a.sum_child aArgs aPath ab.left ab.right
  let bc := b.sum_child bArgs bPath bb.left bb.right
  let s := sumEntry base a.cpu
  let t := sumEntry base b.cpu
  have cpuA : ac.cpu = s := rfl
  have cpuB : bc.cpu = t := rfl
  have ag : SumGeometry base a.cpu s := a.sum_geometry aArgs
  have bg : SumGeometry base b.cpu t := b.sum_geometry bArgs
  have aLeaf := ac.pc
  have bLeaf := bc.pc
  have known : PublicRegisters addressRegisters ac.cpu bc.cpu := by
    refine ⟨aLeaf.trans bLeaf.symm, ?_⟩
    intro r hit
    rw [cpuA, cpuB]
    simp only [addressRegisters, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · change (Crypto.Ed25519.ScalarAdd.X86_64.resultRegion s).base = (Crypto.Ed25519.ScalarAdd.X86_64.resultRegion t).base
      rw [ag.result, bg.result, same.scratch]
    · change (Crypto.Ed25519.ScalarAdd.X86_64.leftRegion s).base = (Crypto.Ed25519.ScalarAdd.X86_64.leftRegion t).base
      rw [ag.left, bg.left, same.scratch]
    · change (Crypto.Ed25519.ScalarAdd.X86_64.rightRegion s).base = (Crypto.Ed25519.ScalarAdd.X86_64.rightRegion t).base
      rw [ag.right, bg.right, same.scratch]
    · change (Crypto.Ed25519.ScalarAdd.X86_64.modulusRegion 136 s).base = (Crypto.Ed25519.ScalarAdd.X86_64.modulusRegion 136 t).base
      rw [ag.table, bg.table]
    · change (Crypto.Ed25519.ScalarAdd.X86_64.linkRegion s).base = (Crypto.Ed25519.ScalarAdd.X86_64.linkRegion t).base
      rw [ag.link, bg.link, same.scratch]
  obtain ⟨_, left⟩ := addition_local ac
  obtain ⟨_, right⟩ := addition_local bc
  have transcript := (addition_observes left).symm.trans ((left.public_trace right operands_checked known).trans (addition_observes right))
  rwa [cpuA, cpuB] at transcript

end Crypto.Ed25519.ScalarReduce.X86_64
