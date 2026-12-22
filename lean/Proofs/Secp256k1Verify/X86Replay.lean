import Proofs.Secp256k1Sign.X86Replay

namespace Crypto.Secp256k1.Verify.X86_64
open ECDH.X86_64 (parentTrace DataGrants ParentForm observes formChecked swap_quad_effect)
open VerifyImage.X86_64 (instructions)
open Crypto.X86_64.Linked (Family)
open Crypto.Keccak256 (decodeSequence instructionAt)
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

set_option maxRecDepth 55000
set_option maxHeartbeats 6500000

open Sign.X86_64 (decodeChunk SignerForm select_effect dec_effect)

def span (start count : Nat) : List Instr :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

structure BoundCode (base : Val) (a : Authority) (s : Cpu) : Prop where
  loaded : Crypto.X86_64.FieldReplay.loaded instructions base s
  rights : CodeAuthority instructions base a

def family (base : Val) : Family Unit where
  bytes _ := instructions
  address _ := base
  decoder _ := decodeChunk
  form _ := SignerForm
  observes _ := observes
  observes_overlay _ := (Sign.X86_64.family .linux base).observes_overlay ()
  memory_effect := by intro r; exact (Sign.X86_64.family .linux base).memory_effect (r := r)
  platform := by intro r; exact (Sign.X86_64.family .linux base).platform (r := r)

def decodeAt := instructionAt
  (decodeSequence decodeChunk Instr.len (byteLength (instructions )) 0 (instructions ))

private theorem baseForm {i : Instr} (h : formChecked i = true) : ParentForm i := by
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

private def signerForm (i : Instr) : Bool :=
  match i.op with
  | .cmov _ .q _ (.reg _ false) => true
  | .un .dec .d (.reg .r13 false) => true
  | .call (.rel _) => i.len == 5
  | _ => formChecked i

private theorem actualForm {i : Instr} (h : signerForm i = true) : SignerForm i := by
  rcases i with ⟨code, size⟩
  unfold signerForm at h
  split at h
  · rename_i cc dst src shape
    change code = _ at shape
    subst code
    exact .select cc dst src size
  · rename_i shape
    change code = _ at shape
    subst code
    exact .decrement size
  · rename_i disp shape
    change code = _ at shape
    subst code
    have len : size = 5 := beq_iff_eq.mp h
    subst size
    exact .inherited (.ordinary (.directCall disp rfl) (by intro _ _ h; cases h) (by intro _ _ h; cases h))
  · exact .inherited (baseForm h)

private def straight (i : Instr) : Bool :=
  match i.op with
  | .call _ => false
  | _ => Crypto.X86_64.linear i

private theorem straight_linear {i : Instr} (h : straight i = true) : Crypto.X86_64.linear i = true := by
  unfold straight at h
  split at h <;> first | contradiction | exact h

private theorem inherited_pc {i : Instr} (form : ParentForm i) {s : Cpu} (before : s.ms = none)
    (after : (X86.step i s).ms = none) (linear : straight i = true) :
    (X86.step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | ordinary regular =>
    cases regular with
    | localInstruction h => exact h.next_pc before after (straight_linear linear)
    | variableShift h => subst i; exact (Crypto.X25519.Invert.X86_64.shift_data s before).2.1
    | directCall displacement h => subst i; cases linear
    | roundBranch h => subst i; cases linear
    | testByte h =>
      subst i
      simp [Crypto.X25519.Invert.X86_64.testLowBit, X86.step, Cpu.stopped, before, Op.lockIllegal, wellFormed2,
        Operand.isMem, Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  | setByte cc r size => rw [step_setcc_reg cc r before]
  | testByte l r size =>
    simp [X86.step, Cpu.stopped, before, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  | swapQuad r n => rw [swap_quad_effect s r n before]


private theorem form_pc {i : Instr} (form : SignerForm i) {s : Cpu} (before : s.ms = none)
    (after : (X86.step i s).ms = none) (linear : straight i = true) :
    (X86.step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | inherited h => exact inherited_pc h before after linear
  | select cc dst src n => rw [select_effect s cc dst src n before]
  | decrement n => rw [dec_effect s n before]

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength (instructions ) ∧ off < 2 ^ 64) &&
      signerForm i && (tail.isEmpty || straight i) && checkFragment (off + i.len) tail


theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (rights : CodeAuthority (instructions ) base a) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off + i.len ≤ byteLength (instructions )) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j, inside, rfl⟩
  change j < i.len at inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by omega)

theorem fragment_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (verified : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : Crypto.X86_64.FieldReplay.loaded (instructions ) base s)
    (rights : CodeAuthority (instructions ) base a) (data : DataGrants a ops s)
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
    have form : SignerForm i := actualForm shape
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (family base) a (X86.step i s) ev out) :
        LinkedReplay (family base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := family base) (r := ()) before fetched form observed access later
    cases tail with
    | nil => simpa only [parentTrace, observed, Option.getD_some] using (attach (.nil _))
    | cons j js =>
      have after := execute_live_before (j :: js) (X86.step i s) live
      have counter := form_pc form before after (by simpa using sequential)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at counter
      have loadedAfter := (attach (.nil _)).keeps_code ⟨rights.code, rights.separate⟩ code
      have later := ih rest counter loadedAfter remaining live
      simpa only [parentTrace, observed, Option.getD_some] using attach later


end Crypto.Secp256k1.Verify.X86_64
