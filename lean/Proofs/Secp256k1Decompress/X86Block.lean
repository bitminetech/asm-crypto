import Proofs.Secp256k1Decompress.X86Entry
import Proofs.Secp256k1PointMul.X86Replay

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority localAccesses operationChecked operation_checked execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open DecompressImage.X86_64 (instructions)

set_option maxRecDepth 21000
set_option maxHeartbeats 2400000

def formChecked (i : Instr) : Bool :=
  match i.op with
  | .setcc _ (.reg _ false) => true
  | .bin .test .b (.reg _ false) (.reg _ false) => true
  | .bswap .q _ => true
  | _ => operationChecked i.op

private theorem actualForm {i : Instr} (h : formChecked i = true) : ParentForm i := by
  rcases i with ⟨code, size⟩
  unfold formChecked at h
  split at h
  · rename_i cc reg shape
    change code = _ at shape
    subst code
    exact .setByte cc reg size
  · rename_i l r shape
    change code = _ at shape
    subst code
    exact .testByte l r size
  · rename_i reg shape
    change code = _ at shape
    subst code
    exact .swapQuad reg size
  · rename_i noSet noTest _
    exact .ordinary (.localInstruction (operation_checked h)) (by
      intro cc reg eq
      exact noSet cc reg eq) (by
      intro l r eq
      exact noTest l r eq)

private def straight (i : Instr) : Bool :=
  match i.op with
  | .call _ => false
  | _ => Crypto.X86_64.linear i

private theorem straight_linear {i : Instr} (h : straight i = true) : Crypto.X86_64.linear i = true := by
  unfold straight at h
  split at h <;> first | contradiction | exact h

private theorem form_pc {i : Instr} (form : ParentForm i) {s : Cpu} (before : s.ms = none)
    (after : (step i s).ms = none) (linear : straight i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | ordinary regular =>
    cases regular with
    | localInstruction h => exact h.next_pc before after (straight_linear linear)
    | variableShift h => subst i; exact (Crypto.X25519.Invert.X86_64.shift_data s before).2.1
    | directCall displacement h => subst i; cases linear
    | roundBranch h => subst i; cases linear
    | testByte h =>
      subst i
      simp [Crypto.X25519.Invert.X86_64.testLowBit, step, Cpu.stopped, before, Op.lockIllegal, wellFormed2,
        Operand.isMem, Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  | setByte cc r size => rw [step_setcc_reg cc r before]
  | testByte l r size =>
    simp [step, Cpu.stopped, before, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  | swapQuad r n => rw [swap_quad_effect s r n before]

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      formChecked i && (tail.isEmpty || straight i) && checkFragment (off + i.len) tail

def parentTrace : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip, i, (observes s i).getD []) :: parentTrace rest (step i s)

def DataGrants (a : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: more, s =>
    (∃ events, observes s i = some events ∧
      ∀ access ∈ events, ∀ p, DataByte access p → canonical p = true ∧
        (if access.write then a.writable p else a.readable p)) ∧ DataGrants a more (step i s)

theorem data_grants_append (a : Authority) (xs ys : List Instr) (s : Cpu) :
    DataGrants a (xs ++ ys) s ↔ DataGrants a xs s ∧ DataGrants a ys (execute xs s) := by
  induction xs generalizing s with
  | nil => simp [DataGrants, execute]
  | cons i rest ih => simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

theorem trace_append (xs ys : List Instr) (s : Cpu) :
    parentTrace (xs ++ ys) s = parentTrace xs s ++ parentTrace ys (execute xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [parentTrace, List.cons_append, execute, List.foldl_cons]
    rw [ih]
    rfl

theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (rights : CodeAuthority instructions base a) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off + i.len ≤ byteLength instructions) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j, inside, rfl⟩
  change j < i.len at inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by omega)

theorem fragment_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (verified : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded instructions base s)
    (rights : CodeAuthority instructions base a) (data : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay (family base) a s (parentTrace ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨⟨⟨parsed, fits, bound⟩, shape⟩, sequential⟩, rest⟩ := verified
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have access : PermittedAccesses a s i events := ⟨fetch_rights rights pc fits, grants⟩
    have before := execute_live_before (i :: tail) s live
    have fetched := fetch_loaded code pc bound parsed
    have form : ParentForm i := actualForm shape
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (family base) a (step i s) ev out) :
        LinkedReplay (family base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := family base) (r := Image.main) before fetched form observed access later
    cases tail with
    | nil => simpa only [parentTrace, observed, Option.getD_some] using (attach (.nil _))
    | cons j js =>
      have after := execute_live_before (j :: js) (step i s) live
      have counter := form_pc form before after (by simpa using sequential)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at counter
      have loadedAfter := (attach (.nil _)).keeps_code ⟨rights.code, rights.separate⟩ code
      have later := ih rest counter loadedAfter remaining live
      simpa only [parentTrace, observed, Option.getD_some] using attach later

def ordinary (i : Instr) : Bool :=
  match i.op with
  | .setcc _ (.reg _ false) => false
  | .bin .test .b (.reg _ false) (.reg _ false) => false
  | _ => true

theorem ordinary_access (i : Instr) (s : Cpu) (h : ordinary i = true) : observes s i = localAccesses s i := by
  rcases i with ⟨code, size⟩
  unfold ordinary at h
  unfold observes
  split
  · rename_i cc r eq
    change code = _ at eq
    subst code
    cases h
  · rename_i l r eq
    change code = _ at eq
    subst code
    cases h
  · rfl

theorem DataGrants.of_legacy {a : Authority} {ops : List Instr} {s : Cpu}
    (regular : ops.all ordinary = true) (h : Crypto.Poly1305.X86_64.DataGrants a ops s) :
    DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨⟨events, obs, rights⟩, after⟩ := h
    obtain ⟨this, more⟩ := Bool.and_eq_true_iff.mp regular
    exact ⟨⟨events, (ordinary_access i s this).trans obs, rights⟩, ih more after⟩


theorem Invocation.block {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s)
    {u : Cpu} {trace off} {ops : List Instr}
    (path : LinkedReplay (family base) a s trace u)
    (checked : checkFragment off ops = true)
    (regular : ops.all ordinary = true)
    (site : u.rip = base + BitVec.ofNat 64 off)
    (grants : Crypto.Poly1305.X86_64.DataGrants a ops u) (live : (execute ops u).ms = none) :
    LinkedReplay (family base) a u (parentTrace ops u) (execute ops u) := by
  have access := c.access .main
  exact fragment_replay checked site (path.keeps_code access (c.code .main))
    ⟨access.code,access.separate⟩ (.of_legacy regular grants) live

theorem parent_trace_length (ops : List Instr) (s : Cpu) :
    (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => exact congrArg Nat.succ (ih (step i s))

end Crypto.Secp256k1.Decompress.X86_64
