import Proofs.Secp256k1PublicKey.RISCVRejected

namespace Crypto.Secp256k1.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination copies Copied)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 17500
set_option maxHeartbeats 550000

def scalarSaved (s : CPU) := execute storeScalar (tested s)
def generatorLocated (s : CPU) := execute (locate (-0x3bc#64)) (scalarSaved s)
def generatorCopied (s : CPU) := execute (liftPoly (copies copyGenerator 8)) (generatorLocated s)
def unitLocated (s : CPU) := execute (locate (-0x4c4#64)) (generatorCopied s)
def mulPrepared (s : CPU) := execute (liftPoly (copies copyUnit 4)) (unitLocated s)

theorem prepared_from_setup (s : CPU) : execute setupMul (tested s) = mulPrepared s := by
  simp only [setupMul, mulPrepared, unitLocated, generatorCopied, generatorLocated, scalarSaved, execute, List.foldl_append]

theorem accepted_pc {base : Addr} {s : CPU} (c : Invocation base s) (accept : valid (inputValue s) = true) :
    (tested s).pc = base + 428#64 := by
  rw [(native_gate c).pc, original_key c, accept, (enter_native s).pc, c.pc, BitVec.add_assoc]
  rfl

private theorem generator_address {base : Addr} {s : CPU} (c : Invocation base s)
    (accept : valid (inputValue s) = true) :
    (source copyGenerator (generatorLocated s)).base = (constants base).base + 208#64 := by
  change (generatorLocated s).reg 6#5 + 0#64 = _
  rw [BitVec.add_zero]
  unfold generatorLocated
  rw [(located (scalarSaved s) (-0x3bc#64)).table,
    show (scalarSaved s).pc = (tested s).pc + 8#64 from (scalar_stored (tested s)).pc, accepted_pc c accept]
  simp only [constants, BitVec.add_assoc]
  apply congrArg (base + ·)
  decide +kernel

private theorem generator_sp {base : Addr} {s : CPU} (c : Invocation base s) :
    (generatorLocated s).reg 2#5 = s.reg 2#5 - 400#64 := by
  unfold generatorLocated
  rw [(located (scalarSaved s) (-0x3bc#64)).stack]
  change (scalarSaved s).regs[2] = _
  rw [show (scalarSaved s).regs = (tested s).regs from (scalar_stored (tested s)).regs]
  exact (native_gate c).stack.trans (enter_native s).sp

theorem generator_ranges {base : Addr} {s : CPU} (c : Invocation base s)
    (accept : valid (inputValue s) = true) :
    source copyGenerator (generatorLocated s) = regionSlice (constants base) 208 96 ∧
    destination copyGenerator (generatorLocated s) = regionSlice (frame s) 1024 96 := by
  constructor
  · exact congrArg (fun a => (⟨a, 96⟩ : Region)) (generator_address c accept)
  · exact congrArg (fun a => (⟨a, 96⟩ : Region)) (local_base (generator_sp c) 32).symm

theorem generator_ready {base : Addr} {s : CPU} (c : Invocation base s) (accept : valid (inputValue s) = true) :
    Copied copyGenerator (generatorLocated s) (generatorCopied s) 8 := by
  obtain ⟨sourceRange, destRange⟩ := generator_ranges c accept
  have tableFit : 208 + 96 ≤ (constants base).bytes := by change 304 ≤ 368; decide
  have frameFit : 1024 + 96 ≤ (frame s).bytes := by change 1120 ≤ 1392; decide
  apply copied_generator
  · rw [sourceRange]
    exact regionSlice_valid _ _ _ c.tableRead.valid tableFit
  · rw [destRange]
    exact regionSlice_valid _ _ _ c.memoryRead.valid frameFit
  · rw [sourceRange, destRange]
    exact disjoint_subsets c.frameTable
      (regionSlice_inside _ _ _ c.memoryRead.valid frameFit)
      (regionSlice_inside _ _ _ c.tableRead.valid tableFit)

private theorem unit_sp {base : Addr} {s : CPU} (c : Invocation base s) (accept : valid (inputValue s) = true) :
    (unitLocated s).reg 2#5 = s.reg 2#5 - 400#64 := by
  unfold unitLocated
  rw [(located (generatorCopied s) (-0x4c4#64)).stack, (generator_ready c accept).registers 2#5 (by decide)]
  exact generator_sp c

theorem unit_ranges {base : Addr} {s : CPU} (c : Invocation base s)
    (accept : valid (inputValue s) = true) :
    source copyUnit (unitLocated s) = regionSlice (constants base) 40 96 ∧
    destination copyUnit (unitLocated s) = regionSlice (frame s) 1088 96 := by
  constructor
  · apply congrArg (fun a => (⟨a, 96⟩ : Region))
    change (unitLocated s).reg 6#5 + 40#64 = _
    rw [show (unitLocated s).reg 6#5 = (generatorCopied s).pc + 0x3000#64 + (-0x4c4#64) from
      (located (generatorCopied s) (-0x4c4#64)).table]
    rw [(generator_ready c accept).pc,
      show (generatorLocated s).pc = (scalarSaved s).pc + 8#64 from (located (scalarSaved s) (-0x3bc#64)).pc,
      show (scalarSaved s).pc = (tested s).pc + 8#64 from (scalar_stored (tested s)).pc, accepted_pc c accept]
    change base + 428#64 + 8#64 + 8#64 + 48#64 + 0x3000#64 + (-0x4c4#64) + 40#64 = _
    simp only [constants, BitVec.add_assoc]
    apply congrArg (base + ·)
    decide +kernel
  · exact congrArg (fun a => (⟨a, 96⟩ : Region)) (local_base (unit_sp c accept) 96).symm

theorem unit_ready {base : Addr} {s : CPU} (c : Invocation base s) (accept : valid (inputValue s) = true) :
    Copied copyUnit (unitLocated s) (mulPrepared s) 4 := by
  obtain ⟨sourceRange, destRange⟩ := unit_ranges c accept
  have tableFit : 40 + 96 ≤ (constants base).bytes := by change 136 ≤ 368; decide
  have frameFit : 1088 + 96 ≤ (frame s).bytes := by change 1184 ≤ 1392; decide
  apply copied_unit
  · rw [sourceRange]
    exact regionSlice_valid _ _ _ c.tableRead.valid tableFit
  · rw [destRange]
    exact regionSlice_valid _ _ _ c.memoryRead.valid frameFit
  · rw [sourceRange, destRange]
    exact disjoint_subsets c.frameTable
      (regionSlice_inside _ _ _ c.memoryRead.valid frameFit)
      (regionSlice_inside _ _ _ c.tableRead.valid tableFit)

theorem prepared_pc {base : Addr} {s : CPU} (c : Invocation base s) (accept : valid (inputValue s) = true) :
    (mulPrepared s).pc = base + 524#64 := by
  rw [(unit_ready c accept).pc,
    show (unitLocated s).pc = (generatorCopied s).pc + 8#64 from (located (generatorCopied s) (-0x4c4#64)).pc,
    (generator_ready c accept).pc,
    show (generatorLocated s).pc = (scalarSaved s).pc + 8#64 from (located (scalarSaved s) (-0x3bc#64)).pc,
    show (scalarSaved s).pc = (tested s).pc + 8#64 from (scalar_stored (tested s)).pc, accepted_pc c accept]
  change base + 428#64 + 8#64 + 8#64 + 48#64 + 8#64 + 24#64 = base + 524#64
  simp only [BitVec.add_assoc]
  apply congrArg (base + ·)
  decide +kernel

theorem prepared_stack {base : Addr} {s : CPU} (c : Invocation base s) (accept : valid (inputValue s) = true) :
    (mulPrepared s).reg 2#5 = s.reg 2#5 - 400#64 :=
  ((unit_ready c accept).registers 2#5 (by decide)).trans (unit_sp c accept)

end Crypto.Secp256k1.PublicKey.RISCV64
