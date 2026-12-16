import Proofs.KzgQuotientInDomain.X86Code
import Proofs.BlsG1Mul.X86StandardChildCalls
import Proofs.BlsG1Mul.X86StandardAmbient

namespace Crypto.Kzg.QuotientInDomain.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants localAccesses operationChecked operation_checked execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.PointMul.X86_64 (ParentForm observes decodeChunk)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect observes_eq parentTrace)
open Crypto.Kzg.QuotientInDomain.Image

set_option maxRecDepth 21000
set_option maxHeartbeats 45000000

def mainFamily (adx : Bool) (base : Val) : Family Unit where
  bytes _ := (instructions adx)
  address _ := base
  decoder _ := decodeChunk
  form _ := ParentForm
  observes _ := observes
  observes_overlay _ := (Crypto.P256.PointMul.X86_64.family base).observes_overlay .main
  memory_effect := fun {_ _} h => (Crypto.P256.PointMul.X86_64.family base).memory_effect (r := .main) h
  platform := fun {_ _} h => (Crypto.P256.PointMul.X86_64.family base).platform (r := .main) h

private def supported (i : Instr) : Bool :=
  operationChecked i.op ||
    decide (i = ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩) ||
    decide (i = ⟨.shift .shl .q (.reg .rsi) (.imm8 5#8), 4⟩) ||
    decide (i = ⟨.shift .shl .q (.reg .rdi) (.imm8 5#8), 4⟩)

private theorem supported_form {i : Instr} (check : supported i = true) : Crypto.Poly1305.X86_64.LocalForm i := by
  simp only [supported,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with ((regular | rfl) | rfl) | rfl
  · exact operation_checked regular
  · exact .scalar ⟨.shl .q (.reg .rax) 5, rfl⟩
  · exact .scalar ⟨.shl .q (.reg .rsi) 5, rfl⟩
  · exact .scalar ⟨.shl .q (.reg .rdi) 5, rfl⟩

def checkFragment (adx : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt adx off = some i ∧ off + i.len ≤ byteLength (instructions adx) ∧ off < 2 ^ 64) &&
      supported i && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment adx (off + i.len) tail

structure Fragments (adx : Bool) : Prop where
  setupOK : checkFragment adx 0 setup = true
  domainCallOK : decodeAt adx 39 = some (callAt 39 (domainDelta adx))
  startOK : checkFragment adx 44 start = true
  subArgsOK : checkFragment adx 53 subArgs = true
  subCallOK : decodeAt adx 73 = some (callAt 73 (subDelta adx))
  mulArgsOK : checkFragment adx 78 mulArgs = true
  mulCallOK : decodeAt adx 98 = some (callAt 98 (mulDelta adx))
  nextOK : checkFragment adx 103 next = true
  batchArgsOK : checkFragment adx 126 (batchArgs adx) = true
  batchCallOK : decodeAt adx 143 = some (callAt 143 (batchDelta adx))
  clearOK : checkFragment adx 148 clear = true
  diffArgsOK : checkFragment adx 174 diffArgs = true
  diffCallOK : decodeAt adx 193 = some (callAt 193 (subDelta adx))
  scaleArgsOK : checkFragment adx 198 scaleArgs = true
  scaleCallOK : decodeAt adx 219 = some (callAt 219 (mulDelta adx))
  weightArgsOK : checkFragment adx 224 weightArgs = true
  weightCallOK : decodeAt adx 250 = some (callAt 250 (mulDelta adx))
  addArgsOK : checkFragment adx 255 addArgs = true
  addCallOK : decodeAt adx 267 = some (callAt 267 (addDelta adx))
  copyOK : checkFragment adx 272 copy = true
  advanceOK : checkFragment adx 307 advance = true
  finishOK : checkFragment adx 334 finish = true

theorem fragments (adx : Bool) : Fragments adx := by
  cases adx <;> constructor <;> decide +kernel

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
    have form : ParentForm i := .ordinary (.localInstruction (supported_form shape))
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (mainFamily adx base) a (X86.step i s) ev out) :
        LinkedReplay (mainFamily adx base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := mainFamily adx base) (r := ())
        prior fetched form seen access later
    cases tail with
    | nil => simpa only [parentTrace, seen, Option.getD_some] using (attach (.nil _))
    | cons j js =>
      have following := execute_live_before (j :: js) (X86.step i s) live
      have counter := (supported_form shape).next_pc prior following (by simpa using sequential)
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

end Crypto.Kzg.QuotientInDomain.X86_64
