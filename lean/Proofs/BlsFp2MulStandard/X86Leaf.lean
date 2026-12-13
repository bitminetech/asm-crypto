import Proofs.BlsFp2MulStandard.X86LeafWindows
import Proofs.BlsFp2Mul.X86ScalarRegisters
import Proofs.BlsFp2MulStandard.X86ScalarResult

namespace Crypto.BlsFp2MulStandard.X86_64

open Crypto.BlsFp2Mul (fieldRegion read_field_agree)

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem words_view (s : Cpu) (p : Val) : memoryWords s p = Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) p := by
  simp only [memoryWords, Crypto.BlsFpNeg.ARM64.readWords, byteView_read64]

structure PoolReady (sha : Bool) (start curr : Cpu) : Prop where
  words : ∀ op, memoryWords curr (poolRegion sha start op).base = modulusWords
  inverse : curr.mem.readSize .q ((poolRegion sha start .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem PoolReady.of_path {sha : Bool} {base : Val} (c : Invocation sha base) {t : Cpu} {events : List Event}
    (path : Path sha c.cpu c.authority c.cpu events t) : PoolReady sha c.cpu t := by
  have outside (op : Operation) (p : Val) (inPool : (poolRegion sha c.cpu op).Contains p) :
      ¬ (parameters sha c.cpu).exclusive p := by
    rintro (result | scratch)
    · exact c.outputPool op p ⟨result, inPool⟩
    · exact c.stackPool op p ⟨scratch, inPool⟩
  have retained (p : Val) (away : ¬ (parameters sha c.cpu).exclusive p) :
      (byteView t.mem).cells p = (byteView c.cpu.mem).cells p := by
    have eq := path.keeps_unwritable p (fun h => away (c.scopeAuthority.write p h))
    simp only [byteView, Arm64.Memory.ofFn, eq]
  refine ⟨?_, ?_⟩
  · intro op
    have extent : 48 ≤ (poolRegion sha c.cpu op).bytes := by
      cases op <;> cases sha <;> simp [poolRegion, Crypto.BlsFpMul.X86_64.ADX.poolRegion, Crypto.BlsFpMul.X86_64.StandardCall.poolRegion]
    have lowValid : (fieldRegion (poolRegion sha c.cpu op).base).Valid := by
      have full := c.poolValid op
      change (poolRegion sha c.cpu op).base.toNat + (poolRegion sha c.cpu op).bytes ≤ 2^64 at full
      change (poolRegion sha c.cpu op).base.toNat + 48 ≤ 2^64
      omega
    rw [words_view, ← c.modulusValue op]
    apply read_field_agree _ lowValid
    intro p hp
    apply retained p
    apply outside op p
    change (poolRegion sha c.cpu op).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion sha c.cpu op).base.toNat + 48 at hp
    change (poolRegion sha c.cpu op).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion sha c.cpu op).base.toNat + (poolRegion sha c.cpu op).bytes
    exact ⟨hp.1, by have := hp.2; omega⟩
  · rw [← c.inverseValue, byteView_read64, byteView_read64]
    apply read64_eq_of_cells _
    intro i
    apply retained
    apply outside .multiply
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.poolValid .multiply) _
      (by change 48 + i.val < (poolRegion sha c.cpu .multiply).bytes; cases sha <;> change _ < 56 <;> have := i.isLt <;> omega)

def leafCode (sha : Bool) : Operation → List Instr
  | .multiply => if sha then Crypto.BlsFpMul.X86_64.ADX.stagedCode else Crypto.BlsFpMul.X86_64.StandardCall.stagedCode
  | .add => Crypto.BlsFpAdd.X86_64.Standard.fullCode
  | .subtract => Crypto.BlsFpSub.X86_64.Standard.fullCode

def LeafObservation (sha : Bool) (op : Operation) (start : Cpu) (auth : Authority) (s : Cpu) (e : List Event) : Prop :=
  match op with
  | .multiply => if sha then
      Crypto.BlsFpMul.X86_64.ADX.Inputs s (imageAddress sha start.rip .adx) ∧ e = Crypto.BlsFpMul.X86_64.ADX.observe (leafCode sha .multiply) s
    else Crypto.BlsFpMul.X86_64.StandardCall.Inputs s (imageAddress sha start.rip .mul) ∧
      e = Crypto.BlsFpMul.X86_64.StandardCall.observe (leafCode sha .multiply) s
  | .add =>
      Crypto.P256.ModAdd.X86_64.Replay (imageBytes sha .add) (imageAddress sha start.rip .add) auth s (leafCode sha .add) e
        (execute (leafCode sha .add) s)
  | .subtract =>
      Crypto.BlsFpSub.X86_64.Standard.Replay (imageBytes sha .sub) (imageAddress sha start.rip .sub) auth s
        (leafCode sha .subtract) e (execute (leafCode sha .subtract) s)

theorem pool_distance {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (off : Nat) (fits : off < (poolRegion sha c.cpu site.op).bytes) :
    48 ≤ ((poolRegion sha c.cpu site.op).base + BitVec.ofNat 64 off -
      Crypto.BlsFp2MulStandard.address (layout c.cpu) site.arguments.result).toNat := by
  apply caller_outside_delta _ (result_field c site)
  intro hit
  exact pool_apart_destination c site _ ⟨hit, caller_region_contains_offset _ (c.poolValid site.op) _ fits⟩

def dest (s : Cpu) := s.regs.get .rdx
def srcA (s : Cpu) := s.regs.get .rdi
def srcB (s : Cpu) := s.regs.get .rsi

structure LeafWindows (auth : Authority) (start entry : Cpu) : Prop where
  left : ∀ j < 48, canonical (srcA entry + BitVec.ofNat 64 j) = true ∧ auth.readable (srcA entry + BitVec.ofNat 64 j)
  right : ∀ j < 48, canonical (srcB entry + BitVec.ofNat 64 j) = true ∧ auth.readable (srcB entry + BitVec.ofNat 64 j)
  writes : ∀ j < 48, canonical (dest entry + BitVec.ofNat 64 j) = true ∧ auth.writable (dest entry + BitVec.ofNat 64 j)
  link : ∀ j < 8, canonical (entry.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    auth.readable (entry.regs.get .rsp + BitVec.ofNat 64 j)
  linkOutside : ∀ j : Fin 8, 48 ≤ (entry.regs.get .rsp + BitVec.ofNat 64 j.val - dest entry).toNat
  returnOK : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true

theorem leaf_windows {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (ptrs : Pointers c.cpu curr) (ready : CallReady sha site c.cpu curr) :
    LeafWindows c.authority c.cpu (actualEntry sha site c.cpu curr) := by
  have a := ready.left.trans (ptrs.resolve site.arguments.left)
  have b := ready.right.trans (ptrs.resolve site.arguments.right)
  have d := ready.destination.trans (ptrs.resolve site.arguments.result)
  have sp := call_link_region site ready ptrs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j fit
    simpa only [srcA, a] using (operand_bytes c site j fit).1
  · intro j fit
    simpa only [srcB, b] using (operand_bytes c site j fit).2
  · intro j fit
    simpa only [dest, d] using result_bytes c site j fit
  · intro j fit
    simpa only [sp] using nested_read c j fit
  · intro j
    simpa only [sp, dest, d] using link_apart_destination c site j
  · rw [ready.link]
    exact c.localCanonical site

end Crypto.BlsFp2MulStandard.X86_64
