import Proofs.AES128GCMAD.X86Linked
import Proofs.AES128GCMAD.X86Tag
import Proofs.AES128GCMAE.X86Entry
import Proofs.AES128CTR.X86Fragments

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (decodeChunk wrapperPC wrapper_pc_plus)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.AES128CTR.X86_64 (DataGrants operationChecked operation_checked linear observations)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt decodeChunk instructions off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      operationChecked i && (tail.isEmpty || linear i) && checkFragment (off + i.len) tail

set_option maxRecDepth 12000 in
theorem wrapper_fragment {base : Val} {authority : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment off ops = true) (pc : s.rip = wrapperPC base off)
    (image : loaded instructions base s) (code : CodeAuthority instructions base authority)
    (data : DataGrants authority ops s) (live : (execute ops s).ms = none) :
    LinkedReplay (family base) authority s (observations ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, shape⟩, straight⟩, rest⟩ := checked
    obtain ⟨⟨accesses, seen, grants⟩, remaining⟩ := data
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ authority.executable p := by
      rintro _ ⟨j, within, rfl⟩
      change j < i.len at within
      rw [pc, wrapper_pc_plus]
      exact code.code _ (by omega)
    have allowed : PermittedAccesses authority s i accesses := ⟨fetchGranted, grants⟩
    have current := execute_live_before (i :: tail) s live
    have form := operation_checked shape
    have fetched := fetch_loaded image pc bound decoded
    have first : LinkedReplay (family base) authority s [(s.rip, i, accesses)] (step i s) :=
      @LinkedReplay.step Image (family base) authority s (step i s) .wrapper i [] accesses
        current fetched form seen allowed (.nil _)
    simp only [observations, seen, Option.getD_some]
    change LinkedReplay (family base) authority s
      ((s.rip, i, accesses) :: observations tail (step i s)) (execute tail (step i s))
    cases tail with
    | nil => exact first
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := form.next_pc current nextLive (by simpa using straight)
      rw [pc, wrapper_pc_plus] at nextPC
      exact first.append (ih rest nextPC (first.keeps_code code image) remaining live)

private theorem observed_accesses (s : Cpu) {i : Instr} (admitted : operationChecked i = true) :
    ∃ accesses, Crypto.AES128CTR.X86_64.ctrAccesses s i = some accesses := by
  cases operation_checked admitted with
  | scalar form =>
    rw [Crypto.AES128CTR.X86_64.ctr_scalar_accesses form]
    exact Crypto.X86_64.scalar_accesses_defined i s form
  | call _ same | select same | lastRound same | complement _ same =>
    subst i
    exact ⟨_, rfl⟩

theorem grants_of_observations (authority : Authority) (ops : List Instr) (s : Cpu)
    (supported : ops.all operationChecked = true)
    (grants : ∀ e ∈ observations ops s, ∀ a ∈ e.2.2, ∀ p, DataByte a p → canonical p = true ∧
      (if a.write then authority.writable p else authority.readable p)) : DataGrants authority ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at supported
    obtain ⟨data, recorded⟩ := observed_accesses s supported.1
    simp only [observations, recorded, Option.getD_some] at grants
    exact ⟨⟨data, recorded, fun a found p hit => grants _ List.mem_cons_self a found p hit⟩,
      ih (step i s) supported.2 (fun e found => grants e (List.mem_cons_of_mem _ found))⟩

def decodedFragment (start count : Nat) : List Instr :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

def expansionArgs := decodedFragment 22 2
def initialBlocks := decodedFragment 25 20
def associatedArgs := decodedFragment 46 6
def authenticationArgs := decodedFragment 53 6
def lengthArgs := decodedFragment 60 13
def combineTag := decodedFragment 74 4
def decipherArgs := decodedFragment 85 6
def outputWrites := decodedFragment 92 3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3800000 in
theorem checked_fragments :
    checkFragment 0 (Crypto.Poly1305.X86_64.callerEnter 824#64 7 ++ inputHeader) = true ∧
    checkFragment 0x2a [subtractTag, checkSealed] = true ∧
    checkFragment 0x34 (outputHeader ++ [subtractHeader, checkCapacity]) = true ∧
    checkFragment 0x46 [compareLength, checkLength] = true ∧
    checkFragment 0x4f expansionArgs = true ∧ checkFragment 0x5a initialBlocks = true ∧
    checkFragment 0x11d associatedArgs = true ∧ checkFragment 0x140 authenticationArgs = true ∧
    checkFragment 0x163 lengthArgs = true ∧ checkFragment 0x1af combineTag = true ∧
    checkFragment 0x1cf (tagDifference ++ [tagBranch]) = true ∧ checkFragment 0x1ea decipherArgs = true ∧
    checkFragment 0x20a outputWrites = true ∧ checkFragment 0x21b (Crypto.HMACSHA256.X86_64.returnCode 824#64 7) = true := by
  decide +kernel

inductive CallSite
  | expansion | initial | associated | authentication | lengths | decipher

def CallSite.offset : CallSite → Nat
  | .expansion => 0x55
  | .initial => 0x118
  | .associated => 0x13b
  | .authentication => 0x15e
  | .lengths => 0x1aa
  | .decipher => 0x205

def CallSite.target : CallSite → Nat
  | .expansion => expandOffset
  | .initial => encryptOffset
  | .decipher => ctrOffset
  | .associated | .authentication | .lengths => ghashOffset

def CallSite.displacement (site : CallSite) : Val := BitVec.ofNat 64 (site.target - (site.offset + 5))
def CallSite.instruction (site : CallSite) : Instr := ⟨.call (.rel site.displacement), 5⟩
def CallSite.event (site : CallSite) (s : Cpu) : Event := (s.rip, site.instruction, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

set_option maxRecDepth 12000 in
theorem CallSite.checked (site : CallSite) : checkFragment site.offset [site.instruction] = true := by
  cases site <;> decide +kernel

theorem CallSite.target_exact (site : CallSite) (base : Val) :
    wrapperPC base site.offset + 5#64 + site.displacement = wrapperPC base site.target := by
  change (base + BitVec.ofNat 64 site.offset) + 5#64 + BitVec.ofNat 64 (site.target - (site.offset + 5)) = _
  rw [BitVec.add_assoc base, BitVec.add_assoc base]
  congr 1
  cases site <;> decide +kernel

theorem CallSite.native (site : CallSite) {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = wrapperPC base site.offset) (image : loaded instructions base s)
    (code : CodeAuthority instructions base authority) (live : s.ms = none)
    (target : canonical (wrapperPC base site.target) = true)
    (stack : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ authority.writable p) :
    LinkedReplay (family base) authority s [site.event s] (step site.instruction s) := by
  have valid := (congrArg canonical (pc ▸ site.target_exact base)).trans target
  have active : (step site.instruction s).ms = none := by
    rw [CallSite.instruction, step_call_rel _ live valid]
    exact live
  have data : DataGrants authority [site.instruction] s := by
    refine ⟨⟨_, rfl, ?_⟩, trivial⟩
    intro a occurs p hit
    obtain rfl := List.mem_singleton.mp occurs
    exact stack p hit
  have run := wrapper_fragment site.checked pc image code data active
  exact run

end Crypto.AES128GCMAD.X86_64
