import Proofs.BlsSecretKey.X86Input
import Proofs.Poly1305.X86MacFragments

namespace Crypto.BlsSecretKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)

structure Loaded (s out : Cpu) : Prop where
  words : keyRegisters out = digestWords (byteView s.mem) (s.regs.get .rdi)
  memory : out.mem = s.mem
  pc : out.rip = s.rip + 27#64
  live : out.ms = s.ms
  kept : ∀ r ∉ ([.rax, .rcx, .rdx, .r8] : List GPR), out.regs.get r = s.regs.get r

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3000000 in
theorem loaded_key (s : Cpu) (live : s.ms = none) : Loaded s (execute loadKey s) := by
  simp only [loadKey, execute_append, load_limb, live, loadedLimb]
  constructor
  · simp (config := {decide := true}) [keyRegisters, digestWords, Regs.get_set_same, Regs.get_set_ne]
  · rfl
  · simp only [BitVec.add_assoc]
    rfl
  · simpa [live]
  · intro r outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    obtain ⟨rax, rcx, rdx, r8⟩ := outside
    simp [Regs.get_set_ne, rax, rcx, rdx, r8, Ne.symm rax, Ne.symm rcx, Ne.symm rdx, Ne.symm r8]

end Crypto.BlsSecretKey.X86_64
