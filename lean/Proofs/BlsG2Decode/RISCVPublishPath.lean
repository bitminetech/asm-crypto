import Proofs.BlsG2Decode.RISCVPublish
import Proofs.BlsG2Decode.RISCVCopyReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside)
open Crypto.BlsG2Decode.Image (riscvInstructions)
open Crypto.Keccak256 (byteLength)

def publishTrace (s : CPU) : List (List Access) :=
  observations copyArgs s ++ copyTrace (runDecoded copyArgs s) 36

structure PublishReady (s : CPU) : Prop where
  src : (copiedRegion (s.reg 2) 36).Valid
  dst : (copiedRegion (s.reg 18) 36).Valid
  apart : (copiedRegion (s.reg 18) 36).Disjoint (copiedRegion (s.reg 2) 36)

theorem publish_count (s : CPU) : (publishTrace s).length = 219 := by
  rw [publishTrace, List.length_append, copy_trace_length, Crypto.AES128CTR.RISCV64.observations_length]
  rfl

theorem publish_public {s t : CPU} (a : PublishReady s) (b : PublishReady t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) (dst : s.reg 18 = t.reg 18) :
    publishTrace s = publishTrace t := by
  obtain ⟨p, src, dest, count, _⟩ := copy_args s
  obtain ⟨q, src', dest', count', _⟩ := copy_args t
  rw [publishTrace, publishTrace, copy_args_public pc sp dst]
  apply congrArg (List.append _)
  exact copy_trace_public count count'
    (by rw [src]; exact a.src) (by rw [dest]; exact a.dst) (by rw [src, dest]; exact a.apart)
    (by rw [src']; exact b.src) (by rw [dest']; exact b.dst) (by rw [src', dest']; exact b.apart)
    (by rw [p, q, pc]) (src.trans (sp.trans src'.symm)) (dest.trans (dst.trans dest'.symm)) (by decide)

theorem publish_path {base : Addr} {s : CPU} (ready : PublishReady s)
    (pc : s.pc = base + 54#64)
    (image : Loaded riscvInstructions base s.mem) (code : CodeGrants riscvInstructions base s)
    (extent : (⟨base, byteLength riscvInstructions⟩ : Region).Valid)
    (codeApart : (copiedRegion (s.reg 18) 36).Disjoint ⟨base, byteLength riscvInstructions⟩)
    (read : ∀ p, (copiedRegion (s.reg 2) 36).Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, (copiedRegion (s.reg 18) 36).Contains p → s.mem.canWrite p 1 = true)
    (srcAlign : (s.reg 2).toNat % 8 = 0) (dstAlign : (s.reg 18).toNat % 8 = 0) :
    Replay riscvInstructions base s (publishTrace s) (published s) ∧
    Published s (published s) base ∧ (published s).reg 3 = s.reg 3 ∧ (published s).reg 4 = s.reg 4 ∧
    ∀ p, ¬(copiedRegion (s.reg 18) 36).Contains p → (published s).mem.cells p = s.mem.cells p := by
  obtain ⟨here, source, destination, count, memory, regs⟩ := copy_args s
  have args := fragment_replay copy_fragments.1 pc image code
    (DataGrants.no_memory _ _ (by decide +kernel))
  have next : (runDecoded copyArgs s).pc = base + 62#64 := by
    rw [here, pc, BitVec.add_assoc]
    rfl
  have src : (copiedRegion ((runDecoded copyArgs s).reg 29) 36).Valid := by
    rw [source]; exact ready.src
  have dst : (copiedRegion ((runDecoded copyArgs s).reg 30) 36).Valid := by
    rw [destination]; exact ready.dst
  have apart : (copiedRegion ((runDecoded copyArgs s).reg 30) 36).Disjoint
      (copiedRegion ((runDecoded copyArgs s).reg 29) 36) := by
    rw [source, destination]; exact ready.apart
  have grants : CodeGrants riscvInstructions base (runDecoded copyArgs s) :=
    ⟨code.align, by rw [memory]; exact code.executable⟩
  have path := copy_replay next count (by rw [memory]; exact image) grants extent src dst apart
    (by rw [destination]; exact codeApart) (by rw [source, memory]; exact read)
    (by rw [destination, memory]; exact write) (by rw [source]; exact srcAlign)
    (by rw [destination]; exact dstAlign) (n := 36) (by decide)
  have loop := copy_loop _ count src dst apart 36 (by decide)
  have value := publish s pc ready.src ready.dst ready.apart
  refine ⟨append_replay args path, value, ?_, ?_, ?_⟩
  · exact (loop.registers 3 (by decide) (by decide) (by decide) (by decide)).trans
      (regs 3 (by decide) (by decide) (by decide))
  · exact (loop.registers 4 (by decide) (by decide) (by decide) (by decide)).trans
      (regs 4 (by decide) (by decide) (by decide))
  · intro p away
    rw [value.memory]
    exact copied_outside _ _ _ 36 ready.dst p away

#print axioms publish_count
#print axioms publish_public
#print axioms publish_path

end Crypto.BlsG2Decode.RISCV64
