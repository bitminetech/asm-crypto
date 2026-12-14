import Proofs.Secp256k1ModPow.X86Invocation

namespace Crypto.Secp256k1.ModPow.X86_64

open Crypto.P256.ModPow (encodeMont)
open X86
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)
open Crypto.P256.ModMul.X86_64 (readLimbs pushed_byte)

def spillRegion (s : Cpu) : Region := regionSlice (stack s) 160 48

namespace Invocation
variable {base : Val} (c : Invocation base)

theorem opened_state : Opened c.cpu (opened c.cpu) := opened_effect c.cpu c.live

theorem area_open : workArea (opened c.cpu) = regionSlice (stack c.cpu) 0 152 := by
  change (⟨(opened c.cpu).regs.get .rsp - 56#64, 152⟩ : Region) = ⟨c.cpu.regs.get .rsp - 208#64 + 0#64, 152⟩
  rw [c.opened_state.stack, BitVec.sub_sub, BitVec.add_zero]
  rfl

theorem area_inside (p : Val) (hit : (workArea (opened c.cpu)).Contains p) : (stack c.cpu).Contains p := by
  rw [c.area_open] at hit
  exact regionSlice_inside _ 0 152 c.stackValid (by change 152 ≤ 208; decide) p hit

theorem save_base : (spillRegion c.cpu).base = savedBase c.cpu := by
  change (regionSlice (Crypto.HMACSHA256.stackRegion (c.cpu.regs.get .rsp) 208) 160 48).base = _
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem save_valid : (spillRegion c.cpu).Valid :=
  regionSlice_valid _ 160 48 c.stackValid (by change 208 ≤ 208; decide)

theorem save_inside (p : Val) (hit : (spillRegion c.cpu).Contains p) : (stack c.cpu).Contains p :=
  regionSlice_inside _ 160 48 c.stackValid (by change 208 ≤ 208; decide) p hit

theorem opened_table : constantTable (opened c.cpu) = regionSlice (constants c.cpu) 0 40 := by
  change (⟨(opened c.cpu).regs.get .r12, 40⟩ : Region) = ⟨c.cpu.regs.get .rdx + 0#64, 40⟩
  rw [c.opened_state.table, BitVec.add_zero]

theorem opened_exp : publicExponent (opened c.cpu) = exponentInput c.cpu := by
  change (⟨(opened c.cpu).regs.get .rbp, 32⟩ : Region) = ⟨c.cpu.regs.get .rsi, 32⟩
  rw [c.opened_state.exponent]

theorem opened_layout : RoundLayout (opened c.cpu) := by
  constructor
  · rw [c.area_open]
    exact regionSlice_valid _ 0 152 c.stackValid (by change 152 ≤ 208; decide)
  · rw [c.opened_exp]
    exact c.exponent.extent
  · rw [c.opened_table]
    exact regionSlice_valid _ 0 40 c.config.extent (by change 40 ≤ 104; decide)
  · intro p ⟨area, exp⟩
    exact c.frameExponent p ⟨c.area_inside p area, c.opened_exp ▸ exp⟩
  · intro p ⟨area, table⟩
    rw [c.opened_table] at table
    exact c.frameTable p ⟨c.area_inside p area,
      regionSlice_inside _ 0 40 c.config.extent (by change 40 ≤ 104; decide) p table⟩

attribute [local irreducible] opened

theorem original_byte (p : Val) (outside : ¬(stack c.cpu).Contains p) :
    (opened c.cpu).mem.read p = c.cpu.mem.read p := by
  have apart : ¬(spillRegion c.cpu).Contains p := fun h => outside (c.save_inside p h)
  have delta := caller_outside_delta _ c.save_valid p apart
  rw [c.save_base] at delta
  rw [c.opened_state.memory]
  exact pushed_byte c.cpu p delta

theorem original_input : readLimbs (opened c.cpu).mem ((opened c.cpu).regs.get .rdi) =
    readLimbs c.cpu.mem (input c.cpu).base := by
  rw [c.opened_state.input]
  exact read_limbs_of_agreement c.cpu.mem (opened c.cpu).mem (input c.cpu) c.source.extent (by change 32 ≤ 32; decide)
    (fun p hit => c.original_byte p (fun other => c.frameInput p ⟨other, hit⟩))

theorem original_exponent :
    readLimbs (opened c.cpu).mem (publicExponent (opened c.cpu)).base =
      readLimbs c.cpu.mem (exponentInput c.cpu).base := by
  rw [c.opened_exp]
  exact read_limbs_of_agreement _ _ _ c.exponent.extent (by change 32 ≤ 32; decide)
    (fun p hit => c.original_byte p (fun other => c.frameExponent p ⟨other, hit⟩))

theorem original_table : readLimbs (opened c.cpu).mem ((opened c.cpu).regs.get .r12) =
    readLimbs c.cpu.mem (constants c.cpu).base := by
  rw [c.opened_state.table]
  exact read_limbs_of_agreement c.cpu.mem (opened c.cpu).mem (constants c.cpu) c.config.extent (by change 32 ≤ 104; decide)
    (fun p hit => c.original_byte p (fun other => c.frameTable p ⟨other, hit⟩))

theorem original_reciprocal : (opened c.cpu).mem.readSize .q ((opened c.cpu).regs.get .r12 + 32#64) =
    c.cpu.mem.readSize .q ((constants c.cpu).base + 32#64) := by
  rw [c.opened_state.table]
  exact read_word_of_agreement _ _ _ c.config.extent
    (fun p hit => c.original_byte p (fun other => c.frameTable p ⟨other, hit⟩)) 32 (by change 40 ≤ 104; decide)

theorem original_one : readLimbs (opened c.cpu).mem ((opened c.cpu).regs.get .r12 + 40#64) =
    readLimbs c.cpu.mem ((constants c.cpu).base + 40#64) := by
  rw [c.opened_state.table]
  let tail := regionSlice (constants c.cpu) 40 32
  have space : 40 + 32 ≤ (constants c.cpu).bytes := by change 72 ≤ 104; decide
  exact read_limbs_of_agreement _ _ tail (regionSlice_valid _ _ _ c.config.extent space) (by decide : 32 ≤ 32)
    (fun p hit => c.original_byte p (fun other => c.frameTable p
      ⟨other, regionSlice_inside _ 40 32 c.config.extent space p hit⟩))

end Invocation

end Crypto.Secp256k1.ModPow.X86_64
