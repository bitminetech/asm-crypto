import Proofs.BlsFpFromBytes.RISCVStandardTail
import Proofs.BlsFpCanonical.RISCVPrefix
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.BlsFpFromBytes.StandardRISCV64

open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.RISCV64 (Addr CPU Reg Access Width)
open Crypto.Poly1305.RISCV64 (Op DataGrants execute dataGrants_append checkFragment)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)

private abbrev lift := Crypto.AES128CTR.RISCV64.Op.core

open Crypto.BlsFpCanonical.RISCV64 (phase_grants permitted_after frameBase frameMemory reserve reserve_stack
  reserve_effect prologue prologue_split saveStores saved epilogue restoreLoads frame_enter framed)

theorem framing_aligned {base : Addr} (c : Invocation base) : (frameBase c.cpu).toNat % 8 = 0 := by
  have value : (frameBase c.cpu).toNat = (c.cpu.reg 2#5).toNat - 160 := stack_sub 160 (by have := c.stackRoom; omega)
  rw [value]
  have aligned := c.stackAlign
  have room := c.stackRoom
  omega

private theorem frame_write {base : Addr} (c : Invocation base) (off : Nat) (alignment : off % 8 = 0)
    (fits : off + 8 ≤ 160) :
    (Access.write (frameBase c.cpu + BitVec.ofNat 64 off) .double).permitted c.cpu.mem = true := by
  have stores := c.local_region
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ (localRegion c.cpu) stores.1
    (fun p inLocal => c.writeStack p (stores.2 p inLocal)) off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have aligned := framing_aligned c
  omega

private theorem prologue_grants {base : Addr} (c : Invocation base) : DataGrants prologue c.cpu := by
  have windows : SizedWindows 160 [] [2#5] (reserve c.cpu) := by
    constructor
    · simp
    · intro r member off aligned fits
      have reg : r = 2#5 := by simpa using member
      subst r
      rw [reserve_stack]
      exact frame_write c off aligned fits
  have rest := phase_grants (ops := saveStores saved.zipIdx) windows (by decide +kernel)
  rw [prologue_split, dataGrants_append]
  refine ⟨⟨rfl, trivial⟩, ?_⟩
  change DataGrants (saveStores saved.zipIdx) ((scalar (.addi 2 2 (-160#64)) 2).step c.cpu)
  rw [reserve_effect]
  exact rest

theorem framed_stack (s : CPU) : (framed s).reg 2#5 = frameBase s := by
  unfold framed
  change (s.put 2#5 (frameBase s)).reg 2#5 = frameBase s
  simp (config := {decide := true})

private def byteForm : Op → Option (Option Addr)
  | .core (.core (.scalar ⟨.load .byte _ base off, _⟩)) =>
    if base = 10#5 ∧ off.toNat < 48 then some (some off) else none
  | .core (.core (.scalar ⟨.slli .., _⟩)) => some none
  | .core (.core (.scalar ⟨.or .., _⟩)) => some none
  | _ => none

private theorem byteForm_access (op : Op) (s : CPU) (site : Option Addr) (decoded : byteForm op = some site) :
    (op.accesses s).tail = (site.map (fun off => Access.read (s.reg 10#5 + off) .byte)).toList ∧
    ∀ off ∈ site, off.toNat < 48 := by
  cases op with
  | mul | sltu => simp [byteForm] at decoded
  | core ch =>
    cases ch with
    | addImmediateWord => simp [byteForm] at decoded
    | core hm =>
      cases hm with
      | sub | lui | jal => simp [byteForm] at decoded
      | scalar native =>
        obtain ⟨instruction, width⟩ := native
        cases instruction <;> simp [byteForm] at decoded
        case load size dest base offset =>
          cases size <;> simp [byteForm] at decoded
          obtain ⟨⟨rfl, bounds⟩, rfl⟩ := decoded
          exact ⟨rfl, by simpa using bounds⟩
        case slli => subst site; exact ⟨rfl, by simp⟩
        case or => subst site; exact ⟨rfl, by simp⟩


private theorem byte_grants (ops : List Op) (s : CPU)
    (checked : ops.all (fun op => (byteForm op).isSome && !(op.target == some 10#5)) = true)
    (read : ∀ off : Addr, off.toNat < 48 → (Access.read (s.reg 10#5 + off) .byte).permitted s.mem = true) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at checked
    obtain ⟨site, form⟩ := Option.isSome_iff_exists.mp checked.1.1
    have spec := byteForm_access i s site form
    refine ⟨?_, ih _ checked.2 ?_⟩
    · have tails (x : List Access) : x.drop 1 = x.tail := by cases x <;> rfl
      rw [tails, spec.1]
      cases site with
      | none => rfl
      | some off =>
        simp only [Option.map_some, Option.toList_some, List.all_cons, List.all_nil, Bool.and_true]
        exact read off (spec.2 off (by simp))
    · intro off fits
      rw [i.keeps_register s 10#5 checked.1.2]
      exact permitted_after [i] s _ (read off fits)

private theorem input_grants {base : Addr} (c : Invocation base) : DataGrants inputLoads (savedDestination c.cpu) := by
  have savedMem : (savedDestination c.cpu).mem = (execute prologue c.cpu).mem := by rw [frame_enter]; rfl
  apply byte_grants _ _ (by decide +kernel)
  intro off inside
  rw [saved_input, savedMem]
  apply permitted_after
  change (Access.read ((inputRegion c.cpu).base + off) .byte).permitted c.cpu.mem = true
  rw [Access.permitted, show Crypto.RISCV64.Width.byte.bytes = 1 by rfl]
  simp only [Nat.mod_one, BEq.beq, decide_true, Bool.true_and]
  have permitted := Crypto.ARM64.Imported.caller_region_contains_offset _ c.inputValid off.toNat inside
  rw [BitVec.ofNat_toNat] at permitted
  exact c.readInput _ permitted

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem input_prefix_grants {base : Addr} (c : Invocation base) : DataGrants loadPrefix c.cpu := by
  let copy := scalar (.add 9 0 11) 2
  have split : loadPrefix = prologue ++ ([copy] ++ inputLoads) := by simp only [loadPrefix, List.append_assoc]; rfl
  have framedEq : execute prologue c.cpu = framed c.cpu := frame_enter c.cpu
  have copyGrant : DataGrants [copy] (framed c.cpu) := ⟨rfl, trivial⟩
  have inputGrant : DataGrants inputLoads (execute [copy] (framed c.cpu)) := by
    have effect : execute [copy] (framed c.cpu) = savedDestination c.cpu := save_destination c.cpu
    exact effect.symm ▸ input_grants c
  have pairGrant := (dataGrants_append [copy] inputLoads (framed c.cpu)).mpr ⟨copyGrant,inputGrant⟩
  rw [split, dataGrants_append, framedEq]
  exact ⟨prologue_grants c, pairGrant⟩

private theorem aligned_addr (p : Addr) (off : Nat) (pa : p.toNat % 8 = 0) (oa : off % 8 = 0) :
    (p + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem compare_grants {base : Addr} (c : Invocation base) :
    DataGrants compareLimbs (located c.cpu) := by
  have window : SizedWindows 48 [29#5] [] (located c.cpu) := by
    constructor
    · intro r member off aligned fits
      have reg : r = 29#5 := by simpa using member
      subst r
      rw [located_pool, c.pc, ← constants_at, located_memory, ← show (execute prologue c.cpu).mem = frameMemory c.cpu from
        congrArg CPU.mem (frame_enter c.cpu)]
      apply permitted_after
      simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨aligned_addr _ off c.parserAlign aligned,
        Crypto.ARM64.Imported.caller_region_read _ _ c.parserValid c.readParser off 8 (by change off + 8 ≤ 48; omega)⟩
    · simp
  exact phase_grants window (by decide +kernel)

theorem decision_grants {base : Addr} (c : Invocation base) : DataGrants (beforeTest ++ [test]) c.cpu := by
  rw [dataGrants_append, beforeTest, dataGrants_append, dataGrants_append]
  refine ⟨⟨⟨input_prefix_grants c, ?_⟩, ?_⟩, ⟨rfl, trivial⟩⟩
  · exact ⟨rfl, rfl, rfl, trivial⟩
  · rw [Crypto.X25519.Add.RISCV64.execute_append, prefix_effect, locate_effect]
    exact compare_grants c

theorem setup_grants {base : Addr} (c : Invocation base) : DataGrants validSetup (decided c.cpu) := by
  have window : SizedWindows 48 [] [2#5] (decided c.cpu) := by
    constructor
    · simp
    · intro r member off align bound
      have reg : r = 2#5 := by simpa using member
      subst r
      rw [decision_stack, decision_memory, ← show (execute prologue c.cpu).mem = frameMemory c.cpu from
        congrArg CPU.mem (frame_enter c.cpu)]
      exact permitted_after _ _ _ (frame_write c off align (by omega))
  exact phase_grants window (by decide +kernel)

theorem tail_grants {base : Addr} (c : Invocation base) (s : CPU) (code : Addr)
    (stack : s.reg 2#5 = frameBase c.cpu)
    (allowed : ∀ access : Access, access.permitted c.cpu.mem = true → access.permitted s.mem = true) :
    DataGrants (tail code) s := by
  let r := report s code
  have sp : r.reg 2#5 = frameBase c.cpu := by
    simpa (config := {decide := true}) [r, report, CPU.reg, CPU.put] using stack
  have mem : r.mem = s.mem := rfl
  have window : SizedWindows 160 [2#5] [] r := by
    constructor
    · intro reg member off align bound
      have exactReg : reg = 2#5 := by simpa using member
      subst reg
      rw [sp, mem]
      apply allowed
      simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨aligned_addr _ off (framing_aligned c) align,
        Crypto.ARM64.Imported.caller_region_read _ _ c.local_region.1
          (fun p hit => c.readStack p (c.local_region.2 p hit)) off 8 bound⟩
    · simp
  change (List.all _ _ = true) ∧ DataGrants epilogue ((scalar (.addi 10 0 code) 2).step s)
  have state := report_effect s code
  rw [state]
  have split : epilogue = restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 160) 2, scalar .ret 2] := rfl
  rw [split, dataGrants_append]
  exact ⟨rfl, phase_grants window (by decide +kernel), ⟨rfl, rfl, trivial⟩⟩

theorem decision_checked : checkFragment riscvInstructions 0 (beforeTest ++ [test]) = true := by decide +kernel
theorem call_checked : checkFragment riscvInstructions 608 (validSetup ++ [call]) = true := by decide +kernel
theorem accept_checked : checkFragment riscvInstructions 632 (tail 0) = true := by decide +kernel
theorem reject_checked : checkFragment riscvInstructions 664 (tail 10) = true := by decide +kernel

end Crypto.BlsFpFromBytes.StandardRISCV64
