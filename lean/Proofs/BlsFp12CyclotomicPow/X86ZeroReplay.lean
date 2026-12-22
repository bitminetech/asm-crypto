import Proofs.BlsFp12CyclotomicPow.ARMZeroSeedMemory
import Proofs.BlsFp12CyclotomicPow.X86Zero
import Proofs.BlsFp12CyclotomicPow.X86Context
import Proofs.BlsFp12CyclotomicPow.X86EntryReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 384

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView byteView_read)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell DataAccess)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside slice_valid slice_inside)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne initialized_value)

theorem zero_check : scalarCheck 0x23 initZero = true := by decide +kernel

private theorem copy_one_grants (a : Authority) (s : Cpu) (i : Nat) (live : s.ms = none)
    (read : ∀ j < 8, canonical (src s + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.readable (src s + BitVec.ofNat 64 (8 * i + j)))
    (write : ∀ j < 8, canonical (dst s + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.writable (dst s + BitVec.ofNat 64 (8 * i + j))) :
    Grants a (copyOneWord i) s := by
  let off := BitVec.ofNat 64 (8 * i)
  let width := if i = 0 then 3 else 4
  let mid := step (loadWord .rax .rcx off width) s
  have dstEq : mid.regs.get .rdx = dst s := by
    unfold mid loadWord
    rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [dst, Regs.get_set_ne, Cpu.getReg]
  change Grants a [loadWord .rax .rcx off width, saveWord .rdx off .rax width] s
  refine ⟨⟨[⟨false, src s + off, 8⟩], ?_, ?_⟩, ⟨[⟨true, dst s + off, 8⟩], ?_, ?_⟩, trivial⟩
  · simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadWord,
      Crypto.ChaCha20.X86_64.fromReg, src, Ea.addr, Ea.offset]
  · intro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, fits, rfl⟩ := hit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read j fits
  · change observed mid (saveWord .rdx off .rax width) = _
    simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, saveWord,
      Crypto.ChaCha20.X86_64.fromReg, dstEq, Ea.addr, Ea.offset]
  · intro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, fits, rfl⟩ := hit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact write j fits

private theorem copies_grants (a : Authority) (s : Cpu) (live : s.ms = none) (n : Nat)
    (read : ∀ i < n, ∀ j < 8, canonical (src s + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.readable (src s + BitVec.ofNat 64 (8 * i + j)))
    (write : ∀ i < n, ∀ j < 8, canonical (dst s + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.writable (dst s + BitVec.ofNat 64 (8 * i + j))) :
    Grants a ((List.range n).map copyOneWord).flatten s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    let mid := execute ((List.range n).map copyOneWord).flatten s
    have frames :
        src mid = src s ∧ dst mid = dst s ∧ mid.ms = none := by
      clear ih read write
      induction n with
      | zero => exact ⟨rfl, rfl, live⟩
      | succ m ih =>
        unfold mid
        simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
        let t := execute ((List.range m).map copyOneWord).flatten s
        have same := copy_one_effect t m ih.2.2
        change src (execute (copyOneWord m) t) = _ ∧ dst (execute (copyOneWord m) t) = _ ∧
          (execute (copyOneWord m) t).ms = _
        rw [same]
        exact ⟨by simpa (config := {decide := true}) [src, Regs.get_set_ne] using ih.1,
          by simpa (config := {decide := true}) [dst, Regs.get_set_ne] using ih.2.1, ih.2.2⟩
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, grants_append]
    exact ⟨ih (fun i hi => read i (by omega)) (fun i hi => write i (by omega)),
      copy_one_grants a mid n frames.2.2 (by rw [frames.1]; exact read n (by omega))
        (by rw [frames.2.1]; exact write n (by omega))⟩

private theorem word_next (p : Val) (i j : Nat) :
    p + 8#64 + BitVec.ofNat 64 (8 * i + j) = p + BitVec.ofNat 64 (8 * (i + 1) + j) := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  congr 2
  omega

private theorem zeros_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (zero : s.regs.get .rax = 0#64) (n : Nat)
    (write : ∀ i < n, ∀ j < 8, canonical (s.regs.get .rcx + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.writable (s.regs.get .rcx + BitVec.ofNat 64 (8 * i + j))) :
    Grants a (List.replicate n zeroWord).flatten s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, grants_append]
    refine ⟨⟨⟨[⟨true, s.regs.get .rcx, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
    · simp [zeroWord, observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, saveWord,
        Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset]
    · intro access member p hit
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨j, fits, rfl⟩ := hit
      simpa using write 0 (by omega) j fits
    · rw [zero_word s live zero]
      apply ih _ (by exact live) (by simpa (config := {decide := true}) [Regs.get_set_ne] using zero)
      intro i hi j hj
      simp only [Regs.get_set_same]
      rw [word_next]
      exact write (i + 1) (by omega) j hj

theorem copies_register (s : Cpu) (live : s.ms = none) (n : Nat) (r : GPR) (different : r ≠ .rax) :
    let out := execute ((List.range n).map copyOneWord).flatten s
    out.ms = none ∧ out.regs.get r = s.regs.get r := by
  induction n with
  | zero => exact ⟨live, rfl⟩
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    let mid := execute ((List.range n).map copyOneWord).flatten s
    change (execute (copyOneWord n) mid).ms = _ ∧ (execute (copyOneWord n) mid).regs.get r = _
    rw [copy_one_effect mid n ih.1]
    exact ⟨ih.1, by simpa [Regs.get_set_ne, different, Ne.symm different] using ih.2⟩

private theorem zeros_register (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64)
    (n : Nat) (r : GPR) (different : r ≠ .rcx) :
    (execute (List.replicate n zeroWord).flatten s).regs.get r = s.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    let mid := execute (List.replicate n zeroWord).flatten s
    have earlier := zero_prefix s live zero n
    change (execute zeroWord mid).regs.get r = _
    rw [zero_word mid earlier.2.2.2.1 earlier.2.2.1]
    simpa [Regs.get_set_ne, different, Ne.symm different] using ih

private theorem zero_start_keeps (s : Cpu) (live : s.ms = none) (r : GPR) (ax : r ≠ .rax) (cx : r ≠ .rcx) :
    (execute zeroStart s).regs.get r = s.regs.get r := by
  let mid := {s with regs := s.regs.set .rcx (s.regs.get .rbx + 48#64), rip := s.rip + 4#64}
  have prepare : step ⟨.lea .q .rcx {base := some .rbx, disp := 48#64}, 4⟩ s = mid :=
    Crypto.BlsFp2Neg.X86_64.lea_reg s .rcx .rbx 48#64 4 live
  simp only [zeroStart, execute, List.foldl_cons, List.foldl_nil, prepare,
    Crypto.HMACSHA256.X86_64.xor_accumulator _ (show mid.ms = none from live)]
  simp [Cpu.undefBit, mid, Regs.get_set_ne, ax, cx, Ne.symm ax, Ne.symm cx]

private theorem six_pc (s : Cpu) (live : s.ms = none) : (execute ((List.range 6).map copyOneWord).flatten s).rip = s.rip + 46#64 := by
  have code : ((List.range 6).map copyOneWord).flatten =
      copyOneWord 0 ++ copyOneWord 1 ++ copyOneWord 2 ++ copyOneWord 3 ++ copyOneWord 4 ++ copyOneWord 5 := rfl
  simp only [code, execute_append, copy_one_effect, live, BitVec.add_assoc, Nat.reduceMul, if_pos rfl,
    if_neg (by decide : ¬(1 : Nat) = 0), if_neg (by decide : ¬(2 : Nat) = 0),
    if_neg (by decide : ¬(3 : Nat) = 0), if_neg (by decide : ¬(4 : Nat) = 0), if_neg (by decide : ¬(5 : Nat) = 0)]
  rfl

structure ZeroResult (start out : Cpu) : Prop where
  context : Context start out
  stack : out.regs.get .rsp = start.regs.get .rsp - 632#64
  live : out.ms = none
  pc : out.rip = start.rip + 0x22f#64
  value : values (byteView out.mem) (resultRegion start).base = fromFp12 (1 : EthLib.Cryptography.Bls.Fp12)

theorem zero_run {base : Val} (c : Invocation base) (s : Cpu) (ctx : Context c.cpu s)
    (pointers : Pointers c.cpu s) (live : s.ms = none) (pc : s.rip = c.cpu.rip + 0x23#64) :
    Path c.cpu c.authority s (observations initZero s) (execute initZero s) ∧ ZeroResult c.cpu (execute initZero s) := by
  let first := execute zeroArgs s
  let second := execute ((List.range 6).map copyOneWord).flatten first
  let third := execute zeroStart second
  let final := execute initZero s
  have args := zero_args s live
  have constPtr : src first = (constantRegion c.cpu .one).base := by
    change (execute zeroArgs s).regs.get .rcx = _
    rw [args]
    simp (config := {decide := true}) [Regs.get_set_ne, pc, BitVec.add_assoc, constantRegion]
  have dstPtr : dst first = (resultRegion c.cpu).base := by
    change (execute zeroArgs s).regs.get .rdx = _
    rw [args]
    simpa using pointers.output
  have argsMem : first.mem = s.mem := by change (execute zeroArgs s).mem = _; rw [args]
  have live1 : first.ms = none := by change (execute zeroArgs s).ms = _; rw [args]; exact live
  have srcShape : copiedRegion (src first) 6 = constantRegion c.cpu .one := by rw [constPtr]; rfl
  have dstShape : copiedRegion (dst first) 6 = BlsFp12Conjugate.slice (resultRegion c.cpu) 0 48 := by
    rw [dstPtr]
    change (⟨(resultRegion c.cpu).base, 48⟩ : Region) = ⟨(resultRegion c.cpu).base + 0#64, 48⟩
    simp
  have dstValid : (copiedRegion (dst first) 6).Valid := by
    rw [dstShape]
    exact slice_valid _ 0 48 c.resultValid (by change 0 + 48 ≤ 576; decide) (by decide)
  have apart : (copiedRegion (dst first) 6).Disjoint (copiedRegion (src first) 6) := by
    rw [dstShape, srcShape]
    exact fun p h => c.resultConstants .one p ⟨slice_inside _ 0 48 c.resultValid (by change 0 + 48 ≤ 576; decide) (by decide) p h.1, h.2⟩
  have copied := copy_six_prefix first live1 dstValid (srcShape.symm ▸ c.constantsValid .one) apart 6 (by decide)
  have prep := zero_start second copied.2.2.2
  have rbx : second.regs.get .rbx = (resultRegion c.cpu).base := by
    have a := (copies_register first live1 6 .rbx (by decide)).2
    change second.regs.get .rbx = first.regs.get .rbx at a
    rw [a]
    change (execute zeroArgs s).regs.get .rbx = _
    rw [args]
    simpa (config := {decide := true}) [Regs.get_set_ne] using pointers.output
  have tailPtr : third.regs.get .rcx = (resultRegion c.cpu).base + 48#64 := prep.1.trans (congrArg (· + 48#64) rbx)
  have zeroed := zero_prefix third prep.2.2.2.1 prep.2.1 66
  have finalShape : final = execute (List.replicate 66 zeroWord).flatten third := by
    rw [show final = execute initZero s from rfl, zero_partition]
    simp only [execute_append]
    rfl
  have resultMem : byteView final.mem = initializeOne (byteView s.mem) (resultRegion c.cpu).base (constantRegion c.cpu .one).base := by
    rw [finalShape, zeroed.1, tailPtr, show third.mem = second.mem from prep.2.2.1, copied.1, dstPtr, constPtr, argsMem]
    rfl
  have perms : Grants c.authority initZero s := by
    rw [zero_partition, grants_append, grants_append, grants_append]
    refine ⟨⟨⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, copies_grants _ first live1 6 ?_ ?_⟩,
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
    · intro i hi j hj
      rw [constPtr]
      exact c.readConstants .one _ (caller_region_contains_offset _ (c.constantsValid .one) _ (by change 8 * i + j < 48; omega))
    · intro i hi j hj
      rw [dstPtr]
      exact c.writeResult _ (caller_region_contains_offset _ c.resultValid _ (by change 8 * i + j < 576; omega))
    · simp only [execute_append]
      apply zeros_grants _ third prep.2.2.2.1 prep.2.1 66
      intro i hi j hj
      rw [tailPtr, BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
      exact c.writeResult _ (caller_region_contains_offset _ c.resultValid _ (by change 48 + (8 * i + j) < 576; omega))
  have finalLive : final.ms = none := by rw [finalShape]; exact zeroed.2.2.2.1
  have run := scalar_observations zero_check pc perms finalLive (ctx.placed c)
  have stable (p : Val) (outside : ¬(resultRegion c.cpu).Contains p) : final.mem.read p = s.mem.read p := by
    rw [← byteView_read, ← byteView_read, resultMem]
    apply read8_of_cell
    unfold initializeOne
    have outZero : ¬(BlsFp12Conjugate.slice (resultRegion c.cpu) 48 528).Contains p := fun h =>
      outside (slice_inside _ 48 528 c.resultValid (by change 48 + 528 ≤ 576; decide) (by decide) p h)
    rw [writeWords_outside _ _ _ _ p (caller_outside_delta _
      (slice_valid _ 48 528 c.resultValid (by change 48 + 528 ≤ 576; decide) (by decide)) p outZero)]
    exact copied_outside _ _ _ _ (dstPtr ▸ dstValid) _ (fun h => outside
      (slice_inside _ 0 48 c.resultValid (by change 0 + 48 ≤ 576; decide) (by decide) p ((dstPtr ▸ dstShape) ▸ h)))
  have context := ctx.keep (fun p _ h => stable p h)
    (fun p h => stable p (fun hit => c.stackResult p ⟨savedArea_inside c p h, hit⟩))
  have currentOne : Crypto.Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords (byteView s.mem) (constantRegion c.cpu .one).base 6) =
      2 ^ 384 % BlsFpNeg.modulus := by
    rw [← c.identity, ← BlsFp6Mul.ARM64.packed_words]
    apply congrArg Crypto.Kzg.FrMul.pack
    apply BlsFp2Mul.ARM64.readWords_of_cells _ 6 (by exact c.constantsValid .one)
    intro p hit
    exact byteView_cells (ctx.constant c .one p hit)
  refine ⟨by simpa using Path.wrapper run (.nil _), ⟨context, ?_, finalLive, ?_, ?_⟩⟩
  · change final.regs.get .rsp = _
    rw [finalShape, zeros_register third prep.2.2.2.1 prep.2.1 66 .rsp (by decide)]
    rw [show third = execute zeroStart second from rfl, zero_start_keeps _ copied.2.2.2 _ (by decide) (by decide)]
    rw [(copies_register first live1 6 .rsp (by decide)).2]
    change (execute zeroArgs s).regs.get .rsp = _
    rw [args]
    simpa (config := {decide := true}) [Regs.get_set_ne] using pointers.stack
  · change final.rip = _
    rw [finalShape, zeroed.2.2.2.2, prep.2.2.2.2, six_pc first live1]
    change (execute zeroArgs s).rip + 46#64 + 6#64 + BitVec.ofNat 64 (7 * 66) = _
    rw [args, pc]
    simp only [BitVec.add_assoc]
    rfl
  · change values (byteView final.mem) _ = _
    rw [resultMem]
    exact initialized_value _ c.resultValid currentOne

end Crypto.BlsFp12CyclotomicPow.X86_64
