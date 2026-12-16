import Proofs.KzgFft.X86Fragments
namespace Crypto.Kzg.Fft.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants localAccesses operationChecked operation_checked execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.PointMul.X86_64 (observes)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect observes_eq parentTrace)
open Crypto.Kzg.Fft.Image

set_option maxRecDepth 21000
set_option maxHeartbeats 45000000

open Crypto.X86_64 (platformState MemoryEffect)
open Crypto.X25519.Invert.X86_64 (LinkedForm linked_platform)
open Crypto.Poly1305.X86_64 (LocalForm)

inductive Form (i : Instr) : Prop
  | ordinary (h : LinkedForm i)
  | shift (k : ShiftKind) (dst : GPR) (len : Nat) (eq : i = ⟨.shift k .q (.reg dst) .cl, len⟩)

theorem shift_frame (s : Cpu) (other : Mem) (live : s.ms = none)
    (k : ShiftKind) (dst : GPR) (len : Nat) :
    let i : Instr := ⟨.shift k .q (.reg dst) .cl, len⟩
    (step i s).mem = s.mem ∧
    step i {s with mem := other} = {step i s with mem := other} ∧
    platformState (step i s) = platformState s ∧
    (step i s).rip = s.rip + BitVec.ofNat 64 len := by
  have direction (x y : Val) (count : Nat) (cf overflow af : Bool) (f : Flags) :
      (Flags.shiftFlags k .q x y count cf overflow af f).df = f.df := by cases k <;> rfl
  by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, direction, platformState]

def mainFamily (adx : Bool) (base : Val) : Family Unit where
  bytes _ := instructions adx
  address _ := base
  decoder _ := decodeChunk
  form _ := Form
  observes _ := observes
  observes_overlay _ := (Crypto.P256.PointMul.X86_64.family base).observes_overlay .main
  memory_effect := by
    intro r i form s other data live observed reads
    cases form with
    | ordinary h =>
      rw [observes_eq] at observed
      exact h.memory_effect s other data live observed reads
    | shift k dst len eq =>
      subst i
      have p := shift_frame s other live k dst len
      exact ⟨.none,fun _ hit => hit.elim,p.1,p.2.1⟩
  platform := by
    intro r i form s live
    cases form with
    | ordinary h => exact linked_platform h s live
    | shift k dst len eq =>
      subst i
      exact (shift_frame s s.mem live k dst len).2.2.1

theorem supported_form {i : Instr} (check : supported i = true) :
    Form i ∧ ∀ s : Cpu, s.ms = none → (step i s).ms = none → Crypto.X86_64.linear i = true →
      (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  have basic (instr : Instr) (h : LocalForm instr) : Form instr ∧
      ∀ s : Cpu, s.ms = none → (step instr s).ms = none → Crypto.X86_64.linear instr = true →
        (step instr s).rip = s.rip + BitVec.ofNat 64 instr.len :=
    ⟨.ordinary (.localInstruction h),fun _ => h.next_pc⟩
  simp only [supported,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with (((((sh | reg) | rfl) | rfl) | rfl) | rfl)
  · obtain ⟨op,n⟩ := i
    simp only [variableShift] at sh
    split at sh
    · exact ⟨.shift _ _ _ rfl,fun s live _ _ => (shift_frame s s.mem live _ _ _).2.2.2⟩
    · exact ⟨.shift _ _ _ rfl,fun s live _ _ => (shift_frame s s.mem live _ _ _).2.2.2⟩
    · contradiction
  · exact basic _ (operation_checked reg)
  · exact basic _ (.scalar ⟨.shl .q (.reg .rax) 5,rfl⟩)
  · exact basic _ (.scalar ⟨.shl .q (.reg .rdi) 5,rfl⟩)
  · exact basic _ (.scalar ⟨.shl .q (.reg .r9) 5,rfl⟩)
  · exact basic _ (.scalar ⟨.shl .q (.reg .r11) 5,rfl⟩)

variable {adx : Bool}

private theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (rights : CodeAuthority (instructions adx) base a) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off + i.len ≤ byteLength (instructions adx)) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j, inside, rfl⟩
  change j < i.len at inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by omega)

theorem fragment_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (verified : checkFragment adx off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded (instructions adx) base s)
    (rights : CodeAuthority (instructions adx) base a) (data : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay (mainFamily adx base) a s (parentTrace ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨⟨⟨parsed, fits, bound⟩, shape⟩, sequential⟩, rest⟩ := verified
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have access : PermittedAccesses a s i events := ⟨fetch_rights rights pc fits, grants⟩
    have prior := execute_live_before (i :: tail) s live
    have fetched := fetch_loaded code pc bound parsed
    have seen : observes s i = some events := by rw [observes_eq]; exact observed
    have form : Form i := (supported_form shape).1
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (mainFamily adx base) a (X86.step i s) ev out) :
        LinkedReplay (mainFamily adx base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := mainFamily adx base) (r := ())
        prior fetched form seen access later
    cases tail with
    | nil => simpa only [parentTrace, seen, Option.getD_some] using (attach (.nil _))
    | cons j js =>
      have following := execute_live_before (j :: js) (X86.step i s) live
      have counter := (supported_form shape).2 s prior following (by simpa using sequential)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at counter
      have loadedAfter := (attach (.nil _)).keeps_code ⟨rights.code, rights.separate⟩ code
      have later := ih rest counter loadedAfter remaining live
      simpa only [parentTrace, seen, Option.getD_some] using attach later


theorem child_call_replay {base : Val} {auth : Authority} (s : Cpu) (off : Nat) (delta : Int)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 delta) = true)
    (code : Crypto.X86_64.FieldReplay.loaded (instructions adx) base s)
    (authority : CodeAuthority (instructions adx) base auth)
    (decode : decodeAt adx off = some (callAt off delta))
    (fit : off + 5 ≤ byteLength (instructions adx)) (small : off < 2^64)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (mainFamily adx base) auth s
      [(s.rip,callAt off delta,[⟨true,s.regs.get .rsp-8#64,8⟩])]
      (called base off delta s) := by
  let data : List DataAccess := [⟨true,s.regs.get .rsp-8#64,8⟩]
  have permission : PermittedAccesses auth s (callAt off delta) data := by
    constructor
    · intro p inside
      obtain ⟨j,range,rfl⟩ := inside
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
      apply authority.code
      change j < 5 at range
      omega
    · intro a belongs p hit
      obtain rfl := List.mem_singleton.mp belongs
      exact write p hit
  have fetched := fetch_loaded code pc small decode
  have followed := call_effect base off delta s pc live target
  rw [← followed]
  exact LinkedReplay.step (family := mainFamily adx base) (r := ()) live fetched
    (.ordinary (.directCall _ rfl)) rfl permission (.nil _)

#print axioms fragment_replay
end Crypto.Kzg.Fft.X86_64
