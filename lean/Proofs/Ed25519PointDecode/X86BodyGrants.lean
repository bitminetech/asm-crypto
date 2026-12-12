import Proofs.Ed25519PointDecode.X86AdmitDispatch

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants fragmentPlacement_fromText)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess blockObservation)

def ordinaryBody : List ControlFragment :=
  [.init, .select, .first, .second, .corrected, .nonzero, .negzero, .parity, .output, .success, .reject]

def bodyAccess (s : Cpu) (a : DataAccess) : Prop :=
  (∃ (off : Fin 352), off.val + 8 ≤ 352 ∧
    a = ⟨a.write, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩) ∨
  (∃ (off : Fin 96), off.val + 8 ≤ 96 ∧
    a = ⟨true, s.regs.get .rbx + BitVec.ofNat 64 off, 8⟩)

def accessRecipe (i : Instr) : List (Bool × GPR × Nat) :=
  match i.op with
  | .mov .q (.reg _) (.mem ea) => [(false, ea.base.getD .rax, ea.disp.toNat)]
  | .bin _ .q (.reg _) (.mem ea) => [(false, ea.base.getD .rax, ea.disp.toNat)]
  | .mov .q (.mem ea) _ => [(true, ea.base.getD .rax, ea.disp.toNat)]
  | _ => []

def recipeEvent (s : Cpu) (recipe : Bool × GPR × Nat) : DataAccess :=
  ⟨recipe.1, s.regs.get recipe.2.1 + BitVec.ofNat 64 recipe.2.2, 8⟩

def simpleBody (op : Op) : Bool :=
  match op with
  | .mov .q (.reg d) (.mem _) | .mov .b (.reg d) (.imm _) => d != .rsp && d != .rbx
  | .bin _ _ (.reg d) _ => d != .rsp && d != .rbx
  | .mov .q (.mem _) _ => true
  | .lea .q d _ => d != .rsp && d != .rbx
  | _ => false

def recipeSafe (r : Bool × GPR × Nat) : Bool :=
  (r.2.1 == .rsp && decide (r.2.2 + 8 ≤ 352)) ||
  (r.1 && r.2.1 == .rbx && decide (r.2.2 + 8 ≤ 96))

def recipes (f : ControlFragment) : List (Bool × GPR × Nat) :=
  f.code.flatMap accessRecipe

set_option maxRecDepth 16000 in
theorem recipeCertificate (f : ControlFragment) (h : f ∈ ordinaryBody) :
    (recipes f).all recipeSafe = true ∧ (f.code.dropLast).all (fun i => simpleBody i.op) = true := by
  cases f <;> first | decide +kernel | (simp [ordinaryBody] at h)

theorem bodyAccess_of_recipe {s : Cpu} {a : Bool × GPR × Nat} (h : recipeSafe a = true) :
    bodyAccess s (recipeEvent s a) := by
  rcases a with ⟨wr, reg, off⟩
  simp only [recipeSafe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨rfl, fit⟩ | ⟨⟨rfl, rfl⟩, fit⟩
  · exact .inl ⟨⟨off, by omega⟩, fit, rfl⟩
  · exact .inr ⟨⟨off, by omega⟩, fit, rfl⟩

theorem bodyAccess_permitted {base : Val} {c : Caller base} {s : Cpu} {a : DataAccess}
    (stack : s.regs.get .rsp = frameBase c.cpu)
    (output : s.regs.get .rbx = c.cpu.regs.get .rsi) (h : bodyAccess s a) (p : Val) (byte : DataByte a p) :
    canonical p = true ∧ (if a.write then c.clipped.writable p else c.clipped.readable p) := by
  rcases h with ⟨off, fits, addr⟩ | ⟨off, fits, addr⟩
  · rw [addr] at byte
    obtain ⟨j, small, rfl⟩ := byte
    change j < 8 at small
    change canonical (s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧ _
    rw [stack, frameBase_eq]
    have address : (storage c.cpu).base + 240#64 + BitVec.ofNat 64 off.val + BitVec.ofNat 64 j =
        (storage c.cpu).base + BitVec.ofNat 64 (240 + (off.val + j)) := by
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rw [address]
    have inside := caller_region_contains_offset _ c.storageValid (240 + (off.val + j)) (by
      change 240 + (off.val + j) < 648
      omega)
    cases a.write
    · exact c.stackReadable inside
    · exact c.stackWritable inside
  · rw [addr] at byte ⊢
    obtain ⟨j, small, rfl⟩ := byte
    change j < 8 at small
    change canonical (s.regs.get .rbx + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧ _
    rw [output, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.outputWritable (caller_region_contains_offset _ c.outputValid (off.val + j) (by
      change off.val + j < 128
      omega))

theorem recipeRights {base : Val} {c : Caller base} {s : Cpu} {i : Instr}
    (stack : s.regs.get .rsp = frameBase c.cpu) (output : s.regs.get .rbx = c.cpu.regs.get .rsi)
    (safe : (accessRecipe i).all recipeSafe = true)
    (observe : Crypto.BlsFpNeg.X86_64.localAccesses s i = some ((accessRecipe i).map (recipeEvent s))) :
    ∃ events, Crypto.BlsFpNeg.X86_64.localAccesses s i = some events ∧
      ∀ a ∈ events, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then c.clipped.writable p else c.clipped.readable p) := by
  refine ⟨_, observe, ?_⟩
  intro a member p byte
  obtain ⟨r, found, rfl⟩ := List.mem_map.mp member
  exact bodyAccess_permitted stack output (bodyAccess_of_recipe (List.all_eq_true.mp safe _ found)) p byte

theorem bodyOpsMem {f : ControlFragment} (h : f ∈ ordinaryBody) {i : Instr} (seen : i ∈ f.code) :
    i ∈ ordinaryBody.flatMap ControlFragment.code := List.mem_flatMap.mpr ⟨f, h, seen⟩

open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

theorem bodyFragment {base : Val} {c : Caller base} {s : Cpu} (f : ControlFragment)
    (place : Placement base c s)
    (pc : s.rip = base + BitVec.ofNat 64 f.offset)
    (data : observedDataGrants c.clipped f.code s)
    (live : (run f.code s).ms = none) :
    ∃ events, NativePath base c.clipped s events (run f.code s) ∧ events.length = f.code.length ∧
      events = blockObservation f.code s := by
  have t : loaded instructions base s := by
    simpa [Routine.image, Routine.address, Routine.offset] using place.images .decode
  have grant : Crypto.Poly1305.X86_64.CodeAuthority instructions base c.clipped := by
    simpa [Routine.image, Routine.address, Routine.offset] using c.text .decode
  obtain ⟨events, ran, bound, equal⟩ := NativePath.ofSeedAccess (fragmentPlacement_fromText f.checked pc t grant data live)
  exact ⟨events, ran, bound, equal⟩


def ordinaryOps : List Instr := ordinaryBody.flatMap ControlFragment.code

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem ordinaryObserves {i : Instr} (h : i ∈ ordinaryOps) (s : Cpu) :
    localAccesses s i = some ((accessRecipe i).map (recipeEvent s)) := by
  simp only [ordinaryOps, ordinaryBody, List.flatMap_cons, List.flatMap_nil, List.mem_append,
    ControlFragment.code, initializeConstants, firstCheck, secondCheck, compareWords, nonzeroCheck,
    negativeZero, parityCheck, outputCoordinates, success, rejectStatus, List.cons_append,
    List.nil_append, List.mem_nil_iff, List.mem_cons, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first | rfl | simp [stackImmediate, selectRoot, loadStack, xorStack, orRegister, storeOutput, outputImmediate,
        stackOperand, accessRecipe, recipeEvent, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Ea.addr, Ea.offset]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem ordinaryRegs {i : Instr} (h : i ∈ ordinaryOps) (s : Cpu) (live : s.ms = none)
    (running : (step i s).ms = none) :
    (step i s).regs.get .rsp = s.regs.get .rsp ∧ (step i s).regs.get .rbx = s.regs.get .rbx := by
  simp only [ordinaryOps, ordinaryBody, List.flatMap_cons, List.flatMap_nil, List.mem_append,
    ControlFragment.code, initializeConstants, firstCheck, secondCheck, compareWords, nonzeroCheck,
    negativeZero, parityCheck, outputCoordinates, success, rejectStatus, List.cons_append,
    List.nil_append, List.mem_nil_iff, List.mem_cons, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) [stackImmediate, selectRoot, loadStack, xorStack, orRegister,
        storeOutput, outputImmediate, stackOperand, step, Cpu.stopped, live, Op.lockIllegal,
        Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.undefBit, Cpu.halt, Regs.get_set_ne]
    try (split <;> simp)


private theorem ordinaryData {base : Val} {c : Caller base} {s : Cpu} {ops : List Instr}
    (stack : s.regs.get .rsp = frameBase c.cpu) (output : s.regs.get .rbx = c.cpu.regs.get .rsi)
    (before : s.ms = none)
    (members : ∀ i ∈ ops, i ∈ ordinaryOps)
    (safe : (ops.flatMap accessRecipe).all recipeSafe = true)
    (live : (run ops s).ms = none) : observedDataGrants c.clipped ops s := by
  induction ops generalizing s with
  | nil => exact True.intro
  | cons i tail ih =>
    have seen := members i List.mem_cons_self
    have restLive : (run tail (step i s)).ms = none := live
    have running : (step i s).ms = none := execute_live_before tail (step i s) restLive
    have preserved := ordinaryRegs seen s before running
    have separated : (accessRecipe i).all recipeSafe = true ∧ (tail.flatMap accessRecipe).all recipeSafe = true := by
      simpa only [List.flatMap_cons, List.all_append, Bool.and_eq_true] using safe
    exact ⟨recipeRights stack output separated.1 (ordinaryObserves seen s),
      ih (preserved.1.trans stack) (preserved.2.trans output) running
        (fun inst hit => members inst (List.mem_cons_of_mem i hit)) separated.2 restLive⟩

theorem ControlFragment.runBody {base : Val} {c : Caller base} {s : Cpu} (f : ControlFragment)
    (ordinary : f ∈ ordinaryBody) (place : Placement base c s)
    (pc : s.rip = base + BitVec.ofNat 64 f.offset) (live : (run f.code s).ms = none) :
    ∃ events, NativePath base c.clipped s events (run f.code s) ∧ events.length = f.code.length ∧
      events = blockObservation f.code s := by
  apply bodyFragment f place pc _ live
  exact ordinaryData (c := c) place.stack place.output place.live
    (fun _ found => bodyOpsMem ordinary found) (recipeCertificate f ordinary).1 live

end Crypto.Ed25519.PointDecode.X86_64
