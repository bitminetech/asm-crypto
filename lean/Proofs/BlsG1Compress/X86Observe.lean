import Proofs.BlsG1Compress.X86Fragments
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsG1Compress.X86_64

open X86
open Crypto.AES128CTR.X86_64 (observations ctrAccesses)

theorem observe_agrees (ops : List Instr) (s : Cpu)
    (shape : ∀ i ∈ ops, ∀ q, Crypto.P256.ModAdd.X86_64.dataAccesses q i = ctrAccesses q i) :
    wrapperEvents ops s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [wrapperEvents, observations, shape i List.mem_cons_self s,
      ih (step i s) (fun j h => shape j (List.mem_cons_of_mem _ h))]

end Crypto.BlsG1Compress.X86_64
