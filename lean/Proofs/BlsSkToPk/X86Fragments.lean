import Proofs.BlsSkToPk.X86ADXLinked

namespace Crypto.BlsSkToPk.X86_64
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
open Crypto.BlsSkToPk.Image

set_option maxRecDepth 21000
set_option maxHeartbeats 16000000

def instructions := x86Instructions

def mainFamily (base : Val) : Family Unit where
  bytes _ := instructions
  address _ := base
  decoder _ := decodeChunk
  form _ := ParentForm
  observes _ := observes
  observes_overlay _ := (Crypto.P256.PointMul.X86_64.family base).observes_overlay .main
  memory_effect := fun {_ _} h => (Crypto.P256.PointMul.X86_64.family base).memory_effect (r := .main) h
  platform := fun {_ _} h => (Crypto.P256.PointMul.X86_64.family base).platform (r := .main) h

theorem embed_main {base : Val} {affine : Cpu} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (mainFamily base) a s events t) : LinkedReplay (family base affine) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op data tail live fetched form seen grants step ih =>
    exact LinkedReplay.step (family := family base affine) (r := .main) live fetched form seen grants ih

theorem ADX.embed_main {base : Val} {affine : Cpu} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (mainFamily base) a s events t) : LinkedReplay (ADX.family base affine) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op data tail live fetched form seen grants step ih =>
    exact LinkedReplay.step (family := ADX.family base affine) (r := .main) live fetched form seen grants ih

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      operationChecked i.op && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment (off + i.len) tail

theorem fragments :
    checkFragment 0 capture = true ∧
    decodeAt 30 = some (callAt 30 x86SecretDelta) ∧
    checkFragment 35 gate = true ∧
    checkFragment 44 generatorSetup = true ∧
    checkFragment 60 generatorCopy = true ∧
    checkFragment 228 oneSetup = true ∧
    checkFragment 243 oneCopy = true ∧
    checkFragment 289 mulArgs = true ∧
    decodeAt 306 = some (callAt 306 x86MultiplyDelta) ∧
    checkFragment 311 compressArgs = true ∧
    decodeAt 323 = some (callAt 323 x86CompressDelta) ∧
    checkFragment 328 success = true ∧
    checkFragment 333 restore = true := by
  decide +kernel

theorem calls_exact :
    secretCall = [callAt 30 x86SecretDelta] ∧
    mulCall = [callAt 306 x86MultiplyDelta] ∧
    compressCall = [callAt 323 x86CompressDelta] := by
  decide +kernel

private theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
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
    LinkedReplay (mainFamily base) a s (parentTrace ops s) (execute ops s) := by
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
    have form : ParentForm i := .ordinary (.localInstruction (operation_checked shape))
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (mainFamily base) a (X86.step i s) ev out) :
        LinkedReplay (mainFamily base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := mainFamily base) (r := ())
        prior fetched form seen access later
    cases tail with
    | nil => simpa only [parentTrace, seen, Option.getD_some] using (attach (.nil _))
    | cons j js =>
      have following := execute_live_before (j :: js) (X86.step i s) live
      have counter := (operation_checked shape).next_pc prior following (by simpa using sequential)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at counter
      have loadedAfter := (attach (.nil _)).keeps_code ⟨rights.code, rights.separate⟩ code
      have later := ih rest counter loadedAfter remaining live
      simpa only [parentTrace, seen, Option.getD_some] using attach later


theorem child_call_replay {base : Val} {auth : Authority} (s : Cpu) (off : Nat) (delta : Int)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 delta) = true)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (decode : decodeAt off = some (callAt off delta))
    (fit : off + 5 ≤ byteLength instructions) (small : off < 2^64)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (mainFamily base) auth s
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
  exact LinkedReplay.step (family := mainFamily base) (r := ()) live fetched
    (.ordinary (.directCall _ rfl)) rfl permission (.nil _)

end Crypto.BlsSkToPk.X86_64
