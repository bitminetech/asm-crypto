import Proofs.SHA512Block.RISCV64SeedCompressionCall
import Proofs.SHA512Block.RISCV64SeedOutputReference

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.SHA512SeedImage.RISCV64 (final)

def digestReset : List Op := [scalar (.addi 5 0 0) 2]
def digestResetImage := (final.drop 76).take 1

theorem digestReset_decodes : digestResetImage.mapM decodeChunk = some digestReset := by decide +kernel

structure DigestResetView (s out : CPU) : Prop where
  index : out.reg 5#5 = 0#64
  context : out.reg 8#5 = s.reg 8#5
  destination : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 2#64

theorem digestReset_effect (s : CPU) :
    DigestResetView s (execute digestReset s) := by
  constructor <;> simp (config := {decide := true}) [digestReset, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

private theorem hashSource_eq (s reset : CPU) (core : CPU) (block : Block)
    (compressed : OneBlockResult s core block) (ready : DigestResetView core reset)
    (ctx : s.reg 8#5 = s.reg 10#5) (i : Fin 8) :
    hashValue reset i.val = (compress block (inputHash s)).words.get i := by
  have restored : core.reg 8#5 = s.reg 8#5 := compressed.saved ⟨1, by decide⟩
  unfold hashValue hashSlot
  rw [ready.context, restored, ctx, ready.memory]
  exact compressed.digest i

theorem emitAfterCompression (entry core : CPU) (block : Block)
    (compressed : OneBlockResult entry core block) (ctx : entry.reg 8#5 = entry.reg 10#5)
    (disjoint : DigestDisjoint (execute digestReset core)) :
    let out := emitDigest (execute digestReset core) 8
    (∀ i : Fin 64, out.mem.read8 (entry.reg 9#5 + BitVec.ofNat 64 i.val) =
      (compress block (inputHash entry)).bytes[i.val].toBitVec) ∧
      out.reg 2#5 = entry.reg 2#5 ∧ out.pc = entry.reg 1#5 + 44#64 := by
  let reset := execute digestReset core
  have ready := digestReset_effect core
  have stores := emitDigest_effect reset ready.index disjoint 8 (by decide)
  have restored : core.reg 9#5 = entry.reg 9#5 :=
    compressed.saved ⟨2, by decide⟩
  have dst : reset.reg 9#5 = entry.reg 9#5 := ready.destination.trans restored
  refine ⟨?_, stores.stack.trans (ready.stack.trans compressed.stack), ?_⟩
  · intro i
    rw [← dst]
    exact digestOutput_reference reset _ _ stores (hashSource_eq entry reset core block compressed ready ctx) i
  · have site : reset.pc = core.pc + 2#64 := ready.pc
    rw [stores.pc, site, compressed.returns, BitVec.add_assoc]
    rfl

private theorem digestReset_frame (entry core reset : CPU) (block : Block)
    (compressed : OneBlockResult entry core block) (ready : DigestResetView core reset)
    (disjoint : DigestDisjoint reset) (p : Addr) (frame : outsideFrame entry p)
    (hash : 64 ≤ (p - entry.reg 10#5).toNat) (output : 64 ≤ (p - entry.reg 9#5).toNat) :
    (emitDigest reset 8).mem.cells p = entry.mem.cells p := by
  have stores := emitDigest_effect reset ready.index disjoint 8 (by decide)
  have restored : core.reg 9#5 = entry.reg 9#5 := compressed.saved ⟨2, by decide⟩
  have dst : reset.reg 9#5 = entry.reg 9#5 := ready.destination.trans restored
  have away : 8 * 8 ≤ (p - reset.reg 9#5).toNat := by rw [dst]; exact output
  rw [stores.frame p away, ready.memory]
  exact compressed.outside p frame hash

theorem emitAfterCompression_outside (entry core : CPU) (block : Block)
    (compressed : OneBlockResult entry core block)
    (disjoint : DigestDisjoint (execute digestReset core))
    (p : Addr) (frame : outsideFrame entry p)
    (hash : 64 ≤ (p - entry.reg 10#5).toNat) (output : 64 ≤ (p - entry.reg 9#5).toNat) :
    (emitDigest (execute digestReset core) 8).mem.cells p = entry.mem.cells p :=
  digestReset_frame entry core (execute digestReset core) block compressed (digestReset_effect core)
    disjoint p frame hash output

end Crypto.SHA512Block.RISCV64
