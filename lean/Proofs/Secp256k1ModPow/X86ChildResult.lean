import Proofs.Ed25519ScalarMul.X86Frame
import Proofs.Secp256k1ModPow.X86ChildMemory
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Ed25519.ScalarMul.X86_64 (reordered returnCode successFrame write_eq run_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (NativeResult readLimbs)
open Crypto.X86_64 (byteView)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)

structure RoundProduct (site : ProductSite) (s out : Cpu) : Prop where
  pc : out.rip = s.rip + BitVec.ofNat 64 (site.prepSize + 5)
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  value : (readLimbs out.mem (site.dstSlot out).base).value =
    Crypto.P256.ModMul.referenceValue (tableModulus s) (readLimbs s.mem (site.leftSlot s).base).value (readLimbs s.mem (site.operandSlot s).base).value
  frame : ∀ p, ¬(nestedStack s).Contains p → ¬(site.dstSlot s).Contains p → out.mem.read p = s.mem.read p

theorem bound_reference (m a b : Nat) (positive : 0 < m) : Crypto.P256.ModMul.referenceValue m a b < m := by
  unfold Crypto.P256.ModMul.referenceValue
  let value : Int := (a : Int) * (b : Int) * Crypto.P256.ModMul.radix.gcdA m
  have nonneg : 0 ≤ value % (m : Int) := Int.emod_nonneg _ (by exact_mod_cast positive.ne')
  have fits : value % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ (by exact_mod_cast positive)
  exact (Int.toNat_lt nonneg).mpr fits

private theorem byte_order_bound (w : Words) : ofLE (toLE 32 w.value) = w.value := by
  rw [ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private theorem slot_saved (i : Fin 6) :
    Crypto.X86_64.savedReg i ≠ .rsp ∧ Crypto.X86_64.savedReg i ≠ .rdi ∧
      Crypto.X86_64.savedReg i ≠ .rsi ∧ Crypto.X86_64.savedReg i ≠ .rdx ∧ Crypto.X86_64.savedReg i ≠ .rcx := by
  have checked : ∀ j : Fin 6, Crypto.X86_64.savedReg j ≠ .rsp ∧ Crypto.X86_64.savedReg j ≠ .rdi ∧
      Crypto.X86_64.savedReg j ≠ .rsi ∧ Crypto.X86_64.savedReg j ≠ .rdx ∧ Crypto.X86_64.savedReg j ≠ .rcx := by decide +kernel
  exact checked i

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem ProductSite.product_effect (site : ProductSite) {base : Val} {s : Cpu}
    (enter : ChildEntry site base s (site.callee s)) (ready : RoundReady s)
    (returnCanonical : canonical (s.rip + BitVec.ofNat 64 (site.prepSize + 5)) = true) :
    RoundProduct site s (site.out s) := by
  let leaf := site.callee s
  let out := site.out s
  let g := ready.layout
  have r := enter.regions
  have pure := enter.abstract_inputs g
  have link : canonical (leaf.mem.readSize .q (leaf.regs.get .rsp)) = true := by
    rw [enter.returnPC]
    exact returnCanonical
  let norm := reordered leaf
  let written := Crypto.P256.ModMul.X86_64.writtenState norm
  let cleared := X86.step returnCode written
  obtain ⟨words, wmem, wstack, live, expected⟩ := Crypto.P256.ModMul.X86_64.computed_output norm (enter.inputs ready)
  obtain ⟨newMem, newStack, newLive, _⟩ := successFrame written live
  have final := Crypto.P256.ModMul.X86_64.native_result_from_written norm cleared words
    (r.stack ▸ g.stack_valid) (r.result ▸ g.dst_valid site) (r.stack ▸ r.result ▸ g.stack_dst site)
    link (newMem.trans wmem) (newStack.trans wstack) newLive expected
  have run : out = execute Crypto.P256.ModMul.X86_64.restore cleared := by
    unfold out ProductSite.out Crypto.Ed25519.ScalarMul.X86_64.code
    rw [run_append, run_append, write_eq _ enter.live]
    rfl
  have effect : NativeResult norm out words := run.symm ▸ final.1
  have correct : words.value = Crypto.P256.ModMul.referenceValue (tableModulus s) (readLimbs s.mem (site.leftSlot s).base).value (readLimbs s.mem (site.operandSlot s).base).value := by
    let m := readLimbs s.mem (constantTable s).base
    let a := readLimbs s.mem (site.leftSlot s).base
    let b := readLimbs s.mem (site.operandSlot s).base
    have reduced := (bound_reference m.value a.value b.value ready.modulus.positive).trans m.value_lt
    change _ < 256 ^ 32 at reduced
    have h := effect.value
    rw [pure.table, pure.lhs, pure.rhs, Crypto.P256.ModMul.referenceBytes,
      byte_order_bound m, byte_order_bound a, byte_order_bound b] at h
    have decoded := congrArg ofLE h
    rw [byte_order_bound words, ofLE_toLE, Nat.mod_eq_of_lt reduced] at decoded
    exact decoded
  have restored : out.regs.get .rsp = s.regs.get .rsp := by
    rw [effect.stack, show norm.regs.get .rsp = leaf.regs.get .rsp from rfl, enter.stack, BitVec.sub_add_cancel]
  have outBase : (site.dstSlot out).base = (site.dstSlot s).base := by
    rw [site.dst_base, site.dst_base, restored]
  have mem := effect.memory
  have dest : norm.regs.get .rdi = (site.dstSlot s).base := enter.result.trans (site.dst_base s).symm
  rw [dest] at mem
  have readResult := written_limbs (site.dstSlot s).base words mem
  refine ⟨effect.returns.trans enter.returnPC, effect.live, restored, ?_, ?_, ?_⟩
  · intro i
    have same : norm.regs.get (Crypto.X86_64.savedReg i) = leaf.regs.get (Crypto.X86_64.savedReg i) := by fin_cases i <;> rfl
    obtain ⟨stack, dst, left, right, table⟩ := slot_saved i
    exact ((effect.saved i).trans same).trans (enter.callerSaved _ stack dst left right table)
  · change (readLimbs out.mem (site.dstSlot out).base).value = _
    rw [outBase, readResult]
    exact correct
  · intro p nestedOutside resultOutside
    have result := written_outside (site.dstSlot s) (g.dst_valid site) (by cases site <;> change 32 ≤ 32 <;> decide) words mem p resultOutside
    have notSave : ¬(nestedSave s).Contains p := fun h => nestedOutside
      (Crypto.HMACSHA256.regionSlice_subset _ 0 48 0 56 g.area (by decide) (by decide) (by change 56 ≤ 152; decide) p h)
    have notLink : ¬(nestedLink s).Contains p := fun h => nestedOutside
      (Crypto.HMACSHA256.regionSlice_subset _ 48 8 0 56 g.area (by decide) (by decide) (by change 56 ≤ 152; decide) p h)
    have gap : 48 ≤ (p - savedBase norm).toNat := by
      have outside := caller_outside_delta _ g.save_valid p notSave
      simpa only [← r.save] using outside
    have cached := Crypto.P256.ModMul.X86_64.pushed_byte norm p gap
    have linked := call_write_only enter g p notLink
    exact result.trans (cached.trans linked)

end Crypto.Secp256k1.ModPow.X86_64
