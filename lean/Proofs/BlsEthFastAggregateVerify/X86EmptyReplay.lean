import Proofs.BlsEthFastAggregateVerify.X86EmptyFamily

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Empty

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay Family)
open Crypto.X86_64.FieldReplay (Replay loaded decodeAt fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)

open Crypto.BlsG1Uncompress.X86_64 (DataGrants keep_fetch_image)
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses local_memory_effect)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority wrapper_form)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)

theorem keep_image {bytes : List (Array UInt8)} {s : Cpu} {i : Instr} {base : Val} {rights : Authority}
    {data : List DataAccess} (image : loaded bytes base s)
    (code : CodeAuthority bytes base rights) (form : WrapperForm () i)
    (live : s.ms = none) (reported : observe s i = some data)
    (access : PermittedAccesses rights s i data) :
    loaded bytes base (step i s) := by
  obtain ⟨effect, touched, memory, _⟩ := form.memory s s.mem data live reported (fun _ _ => rfl)
  intro j inside
  let p := base + BitVec.ofNat 64 j
  have outside : ¬effect.touches p := by
    intro hit
    obtain ⟨a, recorded, writes, stored⟩ := touched p hit
    have allowed := (access.2 a recorded p stored).2
    exact code.separate p (code.code j inside).2 (by simpa [writes] using allowed)
  change UInt8.ofBitVec ((step i s).mem.read p) = _
  rw [memory, effect.frame _ _ outside]
  exact image j inside

def emptyCheckIn (bytes : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeAt decodeChunk bytes off = some i ∧ off + i.len ≤ byteLength bytes ∧ off < 2 ^ 64) &&
        (decide (i = flag) || decide (i = scanHalfword) || (Crypto.Poly1305.X86_64.scalarShape i.op).isSome) &&
        (tail.isEmpty || Crypto.X86_64.linear i) && emptyCheckIn bytes (off + i.len) tail

abbrev emptyCheck (fast : Bool) := emptyCheckIn (bytes fast)

private theorem before_live (s : Cpu) (i : Instr) (active : (step i s).ms = none) : s.ms = none := by
  cases fault : s.ms with
  | none => rfl
  | some _ => simp [step, Cpu.stopped, fault] at active

private theorem earlier_live (code : List Instr) (s : Cpu) (after : (execute code s).ms = none) :
    s.ms = none := by
  induction code generalizing s with
  | nil => exact after
  | cons i tail ih => exact before_live s i (ih (step i s) after)


open Crypto.BlsG1Neg.X86_64 (observations)

def Allowed (rights : Authority) (events : List Event) :=
  ∀ e ∈ events, ∀ a ∈ e.2.2, ∀ p, DataByte a p → canonical p = true ∧
    (if a.write then rights.writable p else rights.readable p)

theorem linked {fast : Bool} {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : emptyCheck fast off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded (bytes fast) base s) (entry : CodeAuthority (bytes fast) base rights)
    (grants : Allowed rights (observations ops s)) (done : (execute ops s).ms = none) :
    LinkedReplay (family fast base) rights s (observations ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [emptyCheck,emptyCheckIn,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, ok⟩, linear⟩, rest⟩ := check
    have form : WrapperForm () i := by
      rcases ok with (rfl | rfl) | sup
      · exact .flagStep
      · exact .halfword
      · exact .localInstruction (wrapper_form sup)
    let data := (localAccesses s i).getD []
    have access : PermittedAccesses rights s i data := by
      refine ⟨?_, grants _ List.mem_cons_self⟩
      rintro _ ⟨j, inside, rfl⟩
      change j < i.len at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have live := earlier_live (i :: tail) s done
    have fetch := fetch_loaded image pc fit parsed
    refine .step (family := family fast base) (r := ()) live fetch form rfl access ?_
    cases tail with
    | nil => exact .nil _
    | cons op restOps =>
      have nextLive := earlier_live (op :: restOps) (step i s) done
      have nextPC := form.next live nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      exact ih rest nextPC (keep_image image entry form live rfl access)
        (fun _ h => grants _ (List.mem_cons_of_mem _ h)) done

theorem blocks (fast : Bool) :
    emptyCheck fast 69 header = true ∧ emptyCheck fast 74 tailScan = true ∧
    emptyCheck fast 135 testTail = true ∧ emptyCheck fast 138 publish = true := by
  cases fast <;> decide +kernel

#print axioms keep_image
#print axioms linked
#print axioms blocks

end Crypto.BlsEthFastAggregateVerify.X86_64.Empty
