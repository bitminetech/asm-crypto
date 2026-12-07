import Proofs.SHA512Final.X86Output

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Final (Input digestState)
open Crypto.Reference.SHA512Block (State)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.SHA512Block.X86_64 (digestAddress finalEmit_reference)

private theorem outputWords (state : Cpu) (expected : State) (source target : Val)
    (ctx : state.regs.get .rbx = source) (dst : state.regs.get .rbp = target)
    (valid : (Region.mk target 64).Valid)
    (outside : ∀ i j : Fin 8,
      ¬(Region.mk target 64).Contains (source + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val))
    (live : state.ms = none)
    (words : ∀ i : Fin 8, state.mem.readSize .q (source + BitVec.ofNat 64 (8 * i.val)) = expected.words.get i)
    (j : Fin 64) :
    (run Crypto.SHA512Block.X86_64.finalEmitCode state).mem.read (target + BitVec.ofNat 64 j.val) =
      expected.bytes[j.val].toBitVec := by
  have address (i : Fin 8) : digestAddress state i.val = source + BitVec.ofNat 64 (8 * i.val) :=
    congrArg (· + BitVec.ofNat 64 (8 * i.val)) ctx
  have gap (i k : Fin 8) :
      64 ≤ (digestAddress state i.val + BitVec.ofNat 64 k.val - state.regs.get .rbp).toNat := by
    rw [address i, dst]
    exact caller_outside_delta _ valid _ (outside i k)
  have values (i : Fin 8) : state.mem.readSize .q (digestAddress state i.val) = expected.words.get i :=
    (congrArg (state.mem.readSize .q) (address i)).trans (words i)
  exact (congrArg (fun p : Val => (run Crypto.SHA512Block.X86_64.finalEmitCode state).mem.read
    (p + BitVec.ofNat 64 j.val)) dst.symm).trans (finalEmit_reference state live gap expected values j)

set_option maxRecDepth 8192 in
theorem emitted_bytes {base a s input} (entry : DigestEntry base a s input)
    (chain : ChainLoaded s input) (tail : TailLoaded s input) (j : Fin 64) :
    (emitted s input).mem.read (s.regs.get .rsi + BitVec.ofNat 64 j.val) =
      (digestState input).bytes[j.val].toBitVec := by
  have prior := digest_ready entry
  exact outputWords (digestSite s input) (digestState input) (s.regs.get .rdi) (s.regs.get .rsi)
    prior.state prior.output entry.digestValid
    (fun i k h => entry.digestContext _ ⟨h, chain_byte_context entry.toEntry i k⟩)
    prior.live (digest_chain entry.toBorrowEntry chain tail) j

set_option maxRecDepth 8192 in
theorem final_bytes {base a s input} (entry : ReturnEntry base a s input)
    (chain : ChainLoaded s input) (tail : TailLoaded s input) (j : Fin 64) :
    (done s input).mem.read (s.regs.get .rsi + BitVec.ofNat 64 j.val) =
      (digestState input).bytes[j.val].toBitVec :=
  (congrArg (fun m : Mem => m.read (s.regs.get .rsi + BitVec.ofNat 64 j.val)) (restore_final entry).memory).trans
    (emitted_bytes entry.toDigestEntry chain tail j)

set_option maxRecDepth 8192 in
theorem final_chain {base a s input} (entry : ReturnEntry base a s input)
    (chain : ChainLoaded s input) (tail : TailLoaded s input) (i : Fin 8) :
    (done s input).mem.readSize .q (address s i) = (digestState input).words.get i := by
  refine Eq.trans ?_ (digest_chain entry.toBorrowEntry chain tail i)
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let p := address s i + BitVec.ofNat 64 j
  exact (congrArg (fun m : Mem => m.read p) (restore_final entry).memory).trans
    (emit_keeps entry.toDigestEntry p (fun h => entry.digestContext p ⟨h, chain_byte_context entry.toEntry i ⟨j, fit⟩⟩))

end Crypto.SHA512Final.X86_64
