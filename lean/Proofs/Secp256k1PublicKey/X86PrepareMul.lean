import Proofs.Secp256k1PublicKey.X86Setup
import Proofs.Secp256k1PointMul.X86EntryLocal

namespace Crypto.Secp256k1.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append writeWord)
open Crypto.P256.PointAdd.X86_64 (copies Copied copy_prefix source destination copyAt)
open Crypto.Secp256k1.PointMul.X86_64 (copy_grants)
open Crypto.P256.PointLoad.X86_64 (permits_read permits_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def scalarSaved (s : Cpu) := execute storeScalar (tested s)
def generatorLocated (s : Cpu) := execute (locate 0x24e8#64) (scalarSaved s)
def generatorCopied (s : Cpu) := execute (copies copyGenerator 8) (generatorLocated s)
def unitLocated (s : Cpu) := execute (locate 0x23ca#64) (generatorCopied s)
def mulPrepared (s : Cpu) := execute (copies copyUnit 4) (unitLocated s)

theorem setup_native_shape (s : Cpu) : execute setupMul (tested s) = mulPrepared s := by
  simp only [setupMul, execute_append, mulPrepared, unitLocated, generatorCopied, generatorLocated, scalarSaved]

theorem local_address {s t : Cpu} (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) (off : Nat) :
    t.regs.get .rsp + BitVec.ofNat 64 off = (frame s).base + BitVec.ofNat 64 (920 + off) := by
  unfold frame stackRegion
  rw [stack, BitVec.ofNat_add]
  bv_omega

structure Setup (base : Val) (s : Cpu) : Prop where
  scalar : ScalarStored (tested s) (scalarSaved s)
  generator : Located 0x24e8#64 (scalarSaved s) (generatorLocated s)
  copied : Copied copyGenerator (generatorLocated s) (generatorCopied s) 8
  modulus : Located 0x23ca#64 (generatorCopied s) (unitLocated s)
  unit : Copied copyUnit (unitLocated s) (mulPrepared s) 4
  scalarSP : (tested s).regs.get .rsp = s.regs.get .rsp - 344#64
  generatorSource : source copyGenerator (generatorLocated s) = regionSlice (constants base) 208 96
  generatorDest : destination copyGenerator (generatorLocated s) = regionSlice (frame s) 952 96
  unitSource : source copyUnit (unitLocated s) = regionSlice (constants base) 40 96
  unitDest : destination copyUnit (unitLocated s) = regionSlice (frame s) 1016 96
  stack : (mulPrepared s).regs.get .rsp = s.regs.get .rsp - 344#64
  pc : (mulPrepared s).rip = base + 258#64
  output : (mulPrepared s).regs.get .rbp = s.regs.get .rsi
  live : (mulPrepared s).ms = none

theorem prepare_mul {base : Val} {s : Cpu} {a : Authority} (c : Entry base a s) (yes : valid (inputValue s) = true) :
    Setup base s := by
  have entry := enter_native c
  have gate := native_gate c
  have stack := gate.stack.trans entry.stack
  have scalar : ScalarStored (tested s) (scalarSaved s) := scalar_stored (tested s) gate.live
  have gen : Located 0x24e8#64 (scalarSaved s) (generatorLocated s) := located _ _ scalar.live
  have gsp : (generatorLocated s).regs.get .rsp = s.regs.get .rsp - 344#64 := by
    rw [gen.regs _ (by decide), scalar.regs]
    exact stack
  have gs : source copyGenerator (generatorLocated s) = regionSlice (constants base) 208 96 := by
    apply congrArg (fun z => (⟨z, 96⟩ : Region))
    change (generatorLocated s).regs.get .rdx + 0#64 = _
    rw [BitVec.add_zero, gen.table, scalar.pc, accepted_pc c yes]
    simp only [constants, regionSlice, BitVec.add_assoc]
    apply congrArg (base + ·)
    decide +kernel
  have gd : destination copyGenerator (generatorLocated s) = regionSlice (frame s) 952 96 :=
    congrArg (fun z => (⟨z, 96⟩ : Region)) (local_address gsp 32)
  have gtFit : 208 + 96 ≤ (constants base).bytes := by change 304 ≤ 368; decide
  have gfFit : 952 + 96 ≤ (frame s).bytes := by change 1048 ≤ 1264; decide
  have gsrc : (source copyGenerator (generatorLocated s)).Valid := by
    rw [gs]; exact regionSlice_valid _ _ _ c.tableRead.valid gtFit
  have gdst : (destination copyGenerator (generatorLocated s)).Valid := by
    rw [gd]; exact regionSlice_valid _ _ _ c.stackRead.valid gfFit
  have gap : (destination copyGenerator (generatorLocated s)).Disjoint (source copyGenerator (generatorLocated s)) := by
    rw [gs, gd]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.stackRead.valid gfFit)
      (regionSlice_inside _ _ _ c.tableRead.valid gtFit)
  have copied : Copied copyGenerator (generatorLocated s) (generatorCopied s) 8 :=
    copy_prefix _ _ _ (by decide) gen.live gsrc gdst gap
  have mod : Located 0x23ca#64 (generatorCopied s) (unitLocated s) := located _ _ copied.live
  have usp : (unitLocated s).regs.get .rsp = s.regs.get .rsp - 344#64 :=
    (mod.regs _ (by decide)).trans ((copied.registers _ (by decide)).trans gsp)
  have gLen : ((copies copyGenerator 8).map Instr.len).sum = 71 := by decide +kernel
  have us : source copyUnit (unitLocated s) = regionSlice (constants base) 40 96 := by
    apply congrArg (fun z => (⟨z, 96⟩ : Region))
    change (unitLocated s).regs.get .rdx + 40#64 = _
    rw [mod.table, copied.pc, gLen, gen.pc, scalar.pc, accepted_pc c yes]
    simp only [constants, regionSlice, BitVec.add_assoc]
    apply congrArg (base + ·)
    decide +kernel
  have ud : destination copyUnit (unitLocated s) = regionSlice (frame s) 1016 96 :=
    congrArg (fun z => (⟨z, 96⟩ : Region)) (local_address usp 96)
  have utFit : 40 + 96 ≤ (constants base).bytes := by change 136 ≤ 368; decide
  have ufFit : 1016 + 96 ≤ (frame s).bytes := by change 1112 ≤ 1264; decide
  have usrc : (source copyUnit (unitLocated s)).Valid := by
    rw [us]; exact regionSlice_valid _ _ _ c.tableRead.valid utFit
  have udst : (destination copyUnit (unitLocated s)).Valid := by
    rw [ud]; exact regionSlice_valid _ _ _ c.stackRead.valid ufFit
  have apart : (destination copyUnit (unitLocated s)).Disjoint (source copyUnit (unitLocated s)) := by
    rw [us, ud]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.stackRead.valid ufFit)
      (regionSlice_inside _ _ _ c.tableRead.valid utFit)
  have unit : Copied copyUnit (unitLocated s) (mulPrepared s) 4 :=
    copy_prefix _ _ _ (by decide) mod.live usrc udst apart
  refine ⟨scalar, gen, copied, mod, unit, stack, gs, gd, us, ud, (unit.registers _ (by decide)).trans usp, ?_, ?_, unit.live⟩
  · rw [unit.pc, mod.pc, copied.pc, gLen, gen.pc, scalar.pc, accepted_pc c yes]
    change base + 118#64 + 19#64 + 7#64 + 71#64 + 7#64 + 36#64 = base + 258#64
    simp only [BitVec.add_assoc]
    apply congrArg (base + ·)
    decide +kernel
  · rw [unit.registers _ (by decide), mod.regs _ (by decide), copied.registers _ (by decide),
      gen.regs _ (by decide), scalar.regs, gate.output, entry.output]

end Crypto.Secp256k1.PublicKey.X86_64
