import Proofs.AES128GCMAD.X86DecipherRun

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.X86_64 (byteView)
open Crypto.AES128CTR (readCounter readCounter_block)
open Crypto.AES128CTR.X86_64 (CtrXorSchedule)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack callStack blockAt)
open Crypto.Reference (aes128Expand gcmJ0)
open EthLib.Cryptography.Aes (inc)

theorem decipher_material {base : Val} (call : Invocation base) {s child : Cpu}
    (tag : AfterTag call s) (placed : PlacedDecipher call child)
    (memory : child.mem = s.mem.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x20a)) :
    CtrXorSchedule child (aes128Expand call.key) ∧
      (readCounter (byteView child.mem) (child.regs.get .rsi)).block = inc 32 (gcmJ0 call.iv) := by
  have material : HashMaterial call child := by
    apply tag.state.material.preserved
    intro p inside
    rw [memory]
    apply link_frame
    intro link
    rcases inside with here | here <;> rw [workspace_slot_eq] at here
    · exact regionSlices_disjoint _ 656 8 664 736 call.stackAccess.valid (by decide)
        (by change 664 + 736 ≤ 1536; decide) p ⟨link, here⟩
    · exact regionSlices_disjoint _ 656 8 1464 16 call.stackAccess.valid (by decide)
        (by change 1464 + 16 ≤ 1536; decide) p ⟨link, here⟩
  constructor
  · intro round block
    simpa only [placed.schedule] using material.keys round block
  · rw [placed.counter, readCounter_block]
    exact material.counter

theorem decipher_stack {base : Val} (call : Invocation base) {s : Cpu} (placed : PlacedDecipher call s) :
    Crypto.AES128CTR.X86_64.ctrStackAllocation s = regionSlice (callStack call.cpu) 112 552 := by
  rw [Crypto.AES128CTR.X86_64.ctrStackAllocation, Crypto.AES128CTR.X86_64.ctrXorStack,
    Crypto.Poly1305.X86_64.callerStack, placed.rsp, Crypto.AES128GCMAE.X86_64.workspace_address]
  simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.AES128GCMAD.X86_64
