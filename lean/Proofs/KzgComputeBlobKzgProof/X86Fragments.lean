import Proofs.KzgComputeBlobKzgProof.X86Linked

set_option autoImplicit false

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses rangeEvents rangeEvents_append)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte ScalarLeaf linear linear_pc)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)

abbrev observations := rangeEvents

theorem observations_append (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) :=
  rangeEvents_append a b s

def callForm (i : Instr) : Bool :=
  match i with
  | ⟨.call (.rel _), 5⟩ => true
  | _ => false

def recognized (i : Instr) : Bool :=
  decide (i = ⟨.shift .shl .q (.reg .rax) (.imm8 13#8),4⟩) ||
    decide (i = ⟨.shift .shl .q (.reg .rcx) (.imm8 5#8),4⟩) || (callForm i || (Crypto.Poly1305.X86_64.scalarShape i.op).isSome)

private theorem is_call {i : Instr} (checked : callForm i = true) : ∃ d : Val, i = ⟨.call (.rel d), 5⟩ := by
  unfold callForm at checked
  split at checked
  · exact ⟨_, rfl⟩
  · contradiction

theorem recognized_form {i : Instr} (checked : recognized i = true) : WrapperForm i := by
  rcases Bool.or_eq_true_iff.mp checked with shifts | rest
  · rcases Bool.or_eq_true_iff.mp shifts with shift | shift
    · obtain rfl := of_decide_eq_true shift
      exact .scalar ⟨.shl .q (.reg .rax) 13, rfl⟩
    · obtain rfl := of_decide_eq_true shift
      exact .scalar ⟨.shl .q (.reg .rcx) 5, rfl⟩
  rcases Bool.or_eq_true_iff.mp rest with call | other
  · obtain ⟨d, rfl⟩ := is_call call
    exact .call d
  · obtain ⟨⟨form, eq⟩, _⟩ := Option.isSome_iff_exists.mp other
    exact .scalar ⟨form, eq⟩

theorem recognized_access {i : Instr} (checked : recognized i = true) (s : Cpu) :
    ∃ accesses, localAccesses s i = some accesses := by
  cases recognized_form checked with
  | call _ => exact ⟨_, rfl⟩
  | scalar known =>
    rw [Crypto.HMACSHA256.X86_64.scalar_accesses known]
    exact Crypto.X86_64.scalar_accesses_defined _ s known

def straightInstruction (i : Instr) : Bool := !callForm i && linear i

private theorem next_pc {i : Instr} (checked : recognized i = true) (s : Cpu)
    (live : s.ms = none) (after : (step i s).ms = none) (straight : straightInstruction i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases recognized_form checked with
  | call _ => simp [straightInstruction, callForm] at straight
  | scalar known => exact linear_pc known live after (Bool.and_eq_true_iff.mp straight).2

def checkFragment (profile : Profile) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeAt decodeChunk profile.bytes off = some i ∧
        off + i.len ≤ byteLength profile.bytes ∧ off < 2 ^ 64) &&
      recognized i && (tail.isEmpty || straightInstruction i) && checkFragment profile (off + i.len) tail

private theorem earlier_live (code : List Instr) (s : Cpu) (after : (execute code s).ms = none) :
    s.ms = none := by
  induction code generalizing s with
  | nil => exact after
  | cons i tail ih =>
    have active := ih (step i s) after
    cases fault : s.ms with
    | none => rfl
    | some _ => simp [step, Cpu.stopped, fault] at active

set_option maxRecDepth 10000 in
theorem fragment_replay {profile : Profile} {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkFragment profile off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded profile.bytes base s) (entry : CodeAuthority profile.bytes base rights)
    (grants : ∀ e ∈ observations ops s, ∀ a ∈ e.2.2, ∀ p, DataByte a p → canonical p = true ∧
      (if a.write then rights.writable p else rights.readable p))
    (done : (execute ops s).ms = none) :
    LinkedReplay (family profile base) rights s (observations ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, supported⟩, straight⟩, rest⟩ := check
    have form := recognized_form supported
    obtain ⟨data, observed⟩ := recognized_access supported s
    have access : PermittedAccesses rights s i data := by
      refine ⟨?_, fun a hit => grants (s.rip, i, data) ?_ a hit⟩
      · rintro _ ⟨j, inside, rfl⟩
        change j < i.len at inside
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.code _ (by omega)
      · simp only [observations, rangeEvents, observed, Option.getD_some, List.mem_cons, true_or]
    have live := earlier_live (i :: tail) s done
    have fetch := fetch_loaded image pc fit parsed
    have first : LinkedReplay (family profile base) rights s [(s.rip, i, data)] (step i s) :=
      by
        refine @LinkedReplay.step Unit (family profile base) rights s (step i s) () i [] data live ?_ form ?_ access (.nil _)
        · exact fetch
        · exact observed
    simp only [observations, rangeEvents, observed, Option.getD_some]
    change LinkedReplay (family profile base) rights s
      ((s.rip, i, data) :: observations tail (step i s)) (execute tail (step i s))
    cases tail with
    | nil => exact first
    | cons op restOps =>
      have nextLive := earlier_live (op :: restOps) (step i s) done
      have atNext := next_pc supported s live nextLive (by simpa using straight)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at atNext
      exact first.append (ih rest atNext (first.keeps_code entry image) (fun e hit =>
        grants e (List.mem_cons_of_mem _ hit)) done)

open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)

set_option maxRecDepth 24000 in
theorem enter_checked (profile : Profile) : checkFragment profile 0 (enterCode ++ [capacityBranch]) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem validate_checked (profile : Profile) : checkFragment profile 56 (prepareValidate ++ [validateCall]) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem validated_checked (profile : Profile) : checkFragment profile 75 ([testValidate,invalidBranch]) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem parse_checked (profile : Profile) : checkFragment profile 84 (prepareParse ++ [parseCall]) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem status_checked (profile : Profile) : checkFragment profile 102 ([testStatus,statusBranch]) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem hash_checked (profile : Profile) : checkFragment profile 106 (prepareHash ++ [hashCall]) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem opening_checked (profile : Profile) : checkFragment profile 138 (prepareOpening ++ [openingCall]) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem compress_checked (profile : Profile) : checkFragment profile 177 (prepareCompress ++ [compressCall]) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem success_checked (profile : Profile) : checkFragment profile 192 (success) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem finish_checked (profile : Profile) : checkFragment profile 197 (finishCode) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem short_checked (profile : Profile) : checkFragment profile 212 (shortCode) = true := by
  cases profile <;> decide +kernel

set_option maxRecDepth 24000 in
theorem invalid_checked (profile : Profile) : checkFragment profile 232 (invalidCode) = true := by
  cases profile <;> decide +kernel


end Crypto.Kzg.ComputeBlobKzgProof.X86_64
