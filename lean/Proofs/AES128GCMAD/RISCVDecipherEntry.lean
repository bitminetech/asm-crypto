import Proofs.AES128GCMAD.RISCVDecipherGeometry
import Proofs.AES128GCMAD.RISCVCheckTag

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (DataGrants runDecoded observations ctrXorPC)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack)

set_option maxRecDepth 11000 in
theorem decipher_entry {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (tag : TagChecked call s) (accepted : matched call) :
    let entry := runDecoded decipherArgs s
    Serial base s (observations decipherArgs s) entry ∧ PlacedDecipher call entry ∧ PayloadMaterial call entry := by
  let entry := runDecoded decipherArgs s
  have args := decipher_args_effect s
  have pc : s.pc = wrapperPC base 0x25a := by simpa only [if_pos accepted] using tag.next
  have material : PayloadMaterial call entry :=
    tag.material.kept (fun p _ => congrArg (·.cells p) args.memory)
  have placed : PlacedDecipher call entry := by
    refine ⟨?_, ?_, args.stack.trans tag.stack, args.keys.trans tag.stack,
      args.counter.trans (congrArg (· + 800#64) tag.stack), args.source.trans tag.payload, ?_,
      (congrArg BitVec.toNat args.count).trans tag.work.count, args.mode, args.payload.trans tag.payload, ?_⟩
    · rw [args.pc, pc]
      simp [wrapperPC, ctrXorPC, aesBase, Crypto.AES128CTR.RISCV64.ctrXorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · rw [args.link, pc, wrapper_pc_plus]
    · rw [args.target, tag.work.arguments.output]
      rfl
    · refine ⟨tag.work.arguments.kept ?_, ?_⟩
      · intro r held
        apply args.saved
        simp only [List.mem_cons, List.not_mem_nil, or_false] at held ⊢
        rcases held with rfl | rfl | rfl | rfl | rfl <;> simp
      · rw [args.saved _ (by decide)]
        exact tag.work.count
  exact ⟨wrapper_segment call path rv_decipher_args pc ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, placed, material⟩

end Crypto.AES128GCMAD.RISCV64
