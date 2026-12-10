import Proofs.BlsFpSignBit.X86StandardFinish

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.BlsFpSignBit.Standard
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

def recognized (i : Instr) : Bool := decide (i = readBorrow) || (Crypto.Poly1305.X86_64.scalarShape i.op).isSome

theorem recognized_form {i : Instr} (checked : recognized i = true) : Form .wrapper i := by
  unfold recognized at checked
  rcases Bool.or_eq_true_iff.mp checked with readFlag | other
  · obtain rfl := of_decide_eq_true readFlag
    exact .readFlag
  · obtain ⟨⟨form, eq⟩, _⟩ := Option.isSome_iff_exists.mp other
    exact .scalar ⟨form, eq⟩

private theorem access_value (s : Cpu) (i : Instr) :
    (localAccesses s i).getD [] = (wrapperObserves s i).getD [] := by
  by_cases same : i = readBorrow
  · subst i
    rfl
  · simp only [wrapperObserves, if_neg same]

theorem recognized_access {i : Instr} (checked : recognized i = true) (s : Cpu) :
    ∃ accesses, wrapperObserves s i = some accesses := by
  unfold recognized at checked
  by_cases same : i = readBorrow
  · exact ⟨[], if_pos same⟩
  · have scalarCheck : (Crypto.Poly1305.X86_64.scalarShape i.op).isSome = true := by
      simpa only [decide_eq_false same, Bool.false_or] using checked
    obtain ⟨⟨form, eq⟩, _⟩ := Option.isSome_iff_exists.mp scalarCheck
    have scalar : ScalarLeaf i := ⟨form, eq⟩
    rw [wrapperObserves, if_neg same, Crypto.HMACSHA256.X86_64.scalar_accesses scalar]
    exact Crypto.X86_64.scalar_accesses_defined _ s scalar

private theorem next_pc {i : Instr} (checked : recognized i = true) (s : Cpu)
    (live : s.ms = none) (after : (step i s).ms = none) (straight : linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  unfold recognized at checked
  rcases Bool.or_eq_true_iff.mp checked with readFlag | other
  · obtain rfl := of_decide_eq_true readFlag
    rw [readBorrow, step_setcc_reg .b .rax live]
  · obtain ⟨⟨form, eq⟩, _⟩ := Option.isSome_iff_exists.mp other
    exact linear_pc ⟨form, eq⟩ live after straight

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeAt decodeChunk x86Instructions off = some i ∧
        off + i.len ≤ byteLength x86Instructions ∧ off < 2 ^ 64) &&
      recognized i && (tail.isEmpty || linear i) && checkFragment (off + i.len) tail

private theorem earlier_live (code : List Instr) (s : Cpu) (after : (execute code s).ms = none) :
    s.ms = none := by
  induction code generalizing s with
  | nil => exact after
  | cons i tail ih =>
    have active := ih (step i s) after
    cases fault : s.ms with
    | none => rfl
    | some _ => simp [step, Cpu.stopped, fault] at active

theorem Invocation.wrapper_code {base : Val} (c : Invocation base) : CodeAuthority x86Instructions base c.authority :=
  ⟨fun n fits => c.imageRights .wrapper _ (Crypto.ARM64.Imported.caller_region_contains_offset _ (c.imageValid .wrapper) n fits),
    c.codeReadOnly⟩

set_option maxRecDepth 10000 in
theorem fragment_replay {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkFragment off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded x86Instructions base s) (entry : CodeAuthority x86Instructions base rights)
    (grants : ∀ e ∈ observations ops s, ∀ a ∈ e.2.2, ∀ p, DataByte a p → canonical p = true ∧
      (if a.write then rights.writable p else rights.readable p))
    (done : (execute ops s).ms = none) :
    LinkedReplay (family base) rights s (observations ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, supported⟩, straight⟩, rest⟩ := check
    have form := recognized_form supported
    obtain ⟨data, observed⟩ := recognized_access supported s
    have readData : (localAccesses s i).getD [] = data := by rw [access_value, observed]; rfl
    have access : PermittedAccesses rights s i data := by
      refine ⟨?_, fun a hit => grants (s.rip, i, data) ?_ a hit⟩
      · rintro _ ⟨j, inside, rfl⟩
        change j < i.len at inside
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.code _ (by omega)
      · simp only [observations, rangeEvents, readData, List.mem_cons, true_or]
    have live := earlier_live (i :: tail) s done
    have fetch := fetch_loaded image pc fit parsed
    have first : LinkedReplay (family base) rights s [(s.rip, i, data)] (step i s) :=
      by
        refine @LinkedReplay.step Image (family base) rights s (step i s) .wrapper i [] data live ?_ form ?_ access (.nil _)
        · exact fetch
        · exact observed
    simp only [observations, rangeEvents, readData]
    change LinkedReplay (family base) rights s
      ((s.rip, i, data) :: observations tail (step i s)) (execute tail (step i s))
    cases tail with
    | nil => exact first
    | cons op restOps =>
      have nextLive := earlier_live (op :: restOps) (step i s) done
      have atNext := next_pc supported s live nextLive (by simpa using straight)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at atNext
      exact first.append (ih rest atNext (first.keeps_code entry image) (fun e hit =>
        grants e (List.mem_cons_of_mem _ hit)) done)

theorem prefix_checked : checkFragment 0 beforeCall = true := by decide +kernel
theorem suffix_checked : checkFragment (x86CallOffset + 5) afterCall = true := by decide +kernel

end Crypto.BlsFpSignBit.X86_64.StandardCall
