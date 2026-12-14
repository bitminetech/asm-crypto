import Proofs.Ed25519ScalarMul.X86Serial
import Proofs.Secp256k1ModPow.X86Geometry

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.X86_64 (readLimbs InputValues initialModulus initialLeft initialRight initialInverse)
open Crypto.P256.ModAdd (Words)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)

abbrev accumulator (s : Cpu) := (readLimbs s.mem (resultSlot s).base).value
abbrev multiplicand (s : Cpu) := (readLimbs s.mem (inputSlot s).base).value
abbrev tableModulus (s : Cpu) := (readLimbs s.mem (constantTable s).base).value
abbrev tableInverse (s : Cpu) := (s.mem.readSize .q ((constantTable s).base + 32#64)).toNat
abbrev exponentValue (s : Cpu) := (readLimbs s.mem (publicExponent s).base).value

structure RoundReady (s : Cpu) : Prop where
  layout : RoundLayout s
  modulus : Modulus (tableModulus s) (tableInverse s)
  baseReduced : multiplicand s < tableModulus s
  productReduced : accumulator s < tableModulus s

def ProductSite.out (site : ProductSite) (s : Cpu) := execute Crypto.Ed25519.ScalarMul.X86_64.code (site.callee s)

structure ChildRegions (site : ProductSite) (s t : Cpu) : Prop where
  stack : Crypto.P256.ModMul.X86_64.stackRegion t = nestedStack s
  save : Crypto.P256.ModMul.X86_64.scratchRegion t = nestedSave s
  link : Crypto.P256.ModMul.X86_64.linkRegion t = nestedLink s
  result : Crypto.P256.ModMul.X86_64.resultRegion t = site.dstSlot s
  left : Crypto.P256.ModMul.X86_64.leftRegion t = site.leftSlot s
  right : Crypto.P256.ModMul.X86_64.rightRegion t = site.operandSlot s
  table : Crypto.P256.ModMul.X86_64.tableRegion t = constantTable s

theorem ChildEntry.regions {site : ProductSite} {base : Val} {s t : Cpu} (e : ChildEntry site base s t) :
    ChildRegions site s (reordered t) := by
  have start : savedBase (reordered t) = (workArea s).base := by
    change savedBase t = _
    rw [savedBase, e.stack, BitVec.sub_sub]
    rfl
  constructor
  · simp only [Crypto.P256.ModMul.X86_64.stackRegion, nestedStack, Crypto.HMACSHA256.regionSlice, start]
    simp only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
  · simp only [Crypto.P256.ModMul.X86_64.scratchRegion, nestedSave, Crypto.HMACSHA256.regionSlice, start]
    simp only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
  · unfold Crypto.P256.ModMul.X86_64.linkRegion
    exact congrArg (fun p => Region.mk p 8) (e.stack.trans (nested_link_base s).symm)
  · cases site <;> exact congrArg (fun p => Region.mk p 32) (e.result.trans (ProductSite.dst_base _ s).symm)
  · cases site <;> exact congrArg (fun p => Region.mk p 32) (e.left.trans (ProductSite.left_base _ s).symm)
  · cases site <;> exact congrArg (fun p => Region.mk p 32) (e.right.trans (ProductSite.operand_base _ s).symm)
  · exact congrArg (fun p => Region.mk p 40) e.table

theorem call_write_only {site : ProductSite} {base : Val} {s t : Cpu} (e : ChildEntry site base s t)
    (g : RoundLayout s) (p : Val) (away : ¬(nestedLink s).Contains p) : t.mem.read p = s.mem.read p := by
  rw [e.memory, ← nested_link_base]
  exact write_one_outside _ _ g.link_valid (by change 8 ≤ 8; decide) _ p away

private theorem save_table {s : Cpu} (g : RoundLayout s) : (nestedSave s).Disjoint (constantTable s) :=
  disjoint_subsets g.separateTable g.save_in (fun _ h => h)

private theorem link_table {s : Cpu} (g : RoundLayout s) : (nestedLink s).Disjoint (constantTable s) :=
  disjoint_subsets g.separateTable g.link_in (fun _ h => h)

structure AbstractChildInputs (site : ProductSite) (s t : Cpu) : Prop where
  table : initialModulus t = tableModulus s
  inverse : initialInverse t = tableInverse s
  lhs : initialLeft t = (readLimbs s.mem (site.leftSlot s).base).value
  rhs : initialRight t = (readLimbs s.mem (site.operandSlot s).base).value

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3900000 in
theorem ChildEntry.abstract_inputs {site : ProductSite} {base : Val} {s t : Cpu}
    (entry : ChildEntry site base s t) (g : RoundLayout s) : AbstractChildInputs site s (reordered t) := by
  let r := entry.regions
  obtain ⟨m, l, q, inv⟩ := Crypto.P256.ModMul.X86_64.initial_values (reordered t)
    (r.left ▸ g.left_valid site) (r.right ▸ g.operand_valid site) (r.table ▸ g.table) (r.save ▸ g.save_valid)
    (r.save ▸ r.left ▸ g.save_left site) (r.save ▸ r.right ▸ g.save_operand site)
    (r.save ▸ r.table ▸ save_table g)
  have limbs (region : Region) (valid : region.Valid) (width : 32 ≤ region.bytes)
      (apart : (nestedLink s).Disjoint region) : readLimbs t.mem region.base = readLimbs s.mem region.base := by
    exact read_limbs_of_agreement _ _ region valid width
      (fun p hit => call_write_only entry g p (fun other => apart p ⟨other, hit⟩))
  have keptInv := read_word_of_agreement s.mem t.mem (constantTable s) g.table
    (fun p hit => call_write_only entry g p (fun other => link_table g p ⟨other, hit⟩)) 32 (by change 40 ≤ 40; decide)
  have mem : (reordered t).mem = t.mem := rfl
  constructor
  · rw [m, mem, r.table, limbs _ g.table (by change 32 ≤ 40; decide) (link_table g)]
  · rw [inv, mem, r.table, keptInv]
  · rw [l, mem, r.left, limbs _ (g.left_valid site) (by cases site <;> change 32 ≤ 32 <;> decide) (g.link_left site)]
  · rw [q, mem, r.right, limbs _ (g.operand_valid site) (by cases site <;> change 32 ≤ 32 <;> decide) (g.link_operand site)]

theorem ChildEntry.inputs {site : ProductSite} {base : Val} {s t : Cpu} (e : ChildEntry site base s t)
    (resources : RoundReady s) : InputValues (reordered t) := by
  have r := e.abstract_inputs resources.layout
  refine ⟨e.live, ?_, ?_⟩
  · rw [r.table, r.inverse]
    exact resources.modulus
  · rw [r.rhs, r.table]
    cases site
    · exact resources.productReduced
    · exact resources.baseReduced

end Crypto.Secp256k1.ModPow.X86_64
