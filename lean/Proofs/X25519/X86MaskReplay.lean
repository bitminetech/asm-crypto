import Proofs.X25519.X86LinearPath
import Proofs.X25519.X86Round

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before operation_checked execute_append)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

private theorem mask_expanded :
    swapMaskCode = indexCode ++ fetchLimb :: [copyCount, shiftLimb, maskBit, xorPrevious, copyMask, negateMask] := rfl

private theorem linear_mask {i : Instr} (part : i ∈ swapMaskCode) : LinearForm i := by
  simp only [swapMaskCode, indexCode, wordCode, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at part
  rcases part with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact .standard (operation_checked rfl) rfl | exact .extra .shift | exact .extra .negate

set_option maxRecDepth 16384 in
private theorem mask_exact : checkSetup 231 swapMaskCode = true := by decide +kernel

private theorem scalar_in_stack {a : Authority} {s : Cpu} (stack : StackGrants a (s.regs.get .rsp))
    (i : Fin 255) (j : Nat) (fit : j < 8) :
    (callStackArea (s.regs.get .rsp)).Contains (limbAddress s i.val + BitVec.ofNat 64 j) := by
  have inside : i.val / 64 < 4 := by have := i.isLt; omega
  have x : limbAddress s i.val + BitVec.ofNat 64 j =
      (callStackArea (s.regs.get .rsp)).base + BitVec.ofNat 64 (80 + 8 * (i.val / 64) + j) := by
    unfold limbAddress callStackArea
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [BitVec.sub_add_cancel]
  rw [x]
  exact caller_region_contains_offset _ stack.valid _ (by change _ < 592; omega)

theorem native_mask {base : Val} {scope : BorrowScope} {a : Authority} {s : Cpu}
    (pc : s.rip = base + 231#64) (ready : WorkReady base a s)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (key : Nat) (i : Fin 255) (prior : Bool)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (previous : s.regs.get .r13 = BitVec.ofNat 64 prior.toNat)
    (word : s.readMem .q (limbAddress s i.val) = scalarLimb key (i.val / 64)) :
    NativeReplay base scope a s (straightEvents swapMaskCode s) (execute swapMaskCode s) := by
  have effect := swap_mask_effect s ready.live key i prior counter previous word
  have grants : OperandGrants a swapMaskCode s := by
    rw [mask_expanded, OperandGrants.append]
    have first : OperandGrants a indexCode s :=
      ⟨⟨[], rfl, fun _ empty => nomatch empty⟩, ⟨[], rfl, fun _ empty => nomatch empty⟩, trivial⟩
    refine ⟨first, ?_, ?_⟩
    · let atRead := execute indexCode s
      let addr := limbAddress s i.val
      have position : scalarOperand.addr atRead (atRead.rip + 4#64) = addr :=
        scalar_address s ready.live i counter _
      refine ⟨[⟨false, addr, 8⟩], ?_, ?_⟩
      · have actual : siteAccesses atRead fetchLimb =
            some [⟨false, scalarOperand.addr atRead (atRead.rip + 4#64), 8⟩] := rfl
        rwa [position] at actual
      · intro e here p use
        obtain rfl := List.mem_singleton.mp here
        rcases use with ⟨j, fit, rfl⟩
        have permission := ready.stack.both _ (scalar_in_stack ready.stack i j fit)
        exact ⟨permission.1, permission.2.1⟩
    · exact ⟨⟨[], rfl, fun _ empty => nomatch empty⟩, ⟨[], rfl, fun _ empty => nomatch empty⟩,
        ⟨[], rfl, fun _ empty => nomatch empty⟩, ⟨[], rfl, fun _ empty => nomatch empty⟩,
        ⟨[], rfl, fun _ empty => nomatch empty⟩, ⟨[], rfl, fun _ empty => nomatch empty⟩, trivial⟩
  exact run_linear pc (by decide +kernel) mask_exact ready.images.top ready.images.topRights held
    (fun _ h => linear_mask h) grants effect.2.2.2.2.1

theorem mask_events_agree {s t : Cpu} (i : Fin 255)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (indexS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (indexT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (activeS : (execute swapMaskCode s).ms = none) (activeT : (execute swapMaskCode t).ms = none) :
    straightEvents swapMaskCode s = straightEvents swapMaskCode t := by
  let a := execute indexCode s
  let b := execute indexCode t
  let tail := [copyCount, shiftLimb, maskBit, xorPrevious, copyMask, negateMask]
  have running (u : Cpu) (h : (execute swapMaskCode u).ms = none) :
      (execute (fetchLimb :: tail) (execute indexCode u)).ms = none := by
    rw [mask_expanded, execute_append] at h
    exact h
  have aliveS := running s activeS
  have aliveT := running t activeT
  have frontS : a.ms = none := execute_live_before _ a aliveS
  have frontT : b.ms = none := execute_live_before _ b aliveT
  have startS := execute_live_before swapMaskCode s activeS
  have startT := execute_live_before swapMaskCode t activeT
  have prefixEvents := pure_straight_events pc frontS frontT
    (fun op hit => by
      have near : op ∈ swapMaskCode := by rw [mask_expanded]; exact List.mem_append_left _ hit
      exact linear_mask near)
    (fun op hit state => by
      simp only [indexCode, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> rfl)
  have ripA : a.rip = s.rip + 7 := congrArg (fun st => st.2.1) (index_effect s startS)
  have ripB : b.rip = t.rip + 7 := congrArg (fun st => st.2.1) (index_effect t startT)
  have sameReadPC := ripA.trans ((congrArg (· + 7) pc).trans ripB.symm)
  have fetch (u : Cpu) (awake : u.ms = none) (count : u.regs.get .r12 = BitVec.ofNat 64 i.val) :
      siteAccesses (execute indexCode u) fetchLimb = some [⟨false, limbAddress u i.val, 8⟩] := by
    have rd := scalar_address u awake i count ((execute indexCode u).rip + 4#64)
    change some ([⟨false, scalarOperand.addr (execute indexCode u) ((execute indexCode u).rip + 4#64), 8⟩] : List DataAccess) = _
    rw [rd]
  have datum : limbAddress s i.val = limbAddress t i.val := by simp only [limbAddress, stack]
  have tailS : (execute tail (step fetchLimb a)).ms = none := aliveS
  have tailT : (execute tail (step fetchLimb b)).ms = none := aliveT
  have afterA := execute_live_before tail (step fetchLimb a) tailS
  have afterB := execute_live_before tail (step fetchLimb b) tailT
  have form : LinearForm fetchLimb := .standard (operation_checked rfl) rfl
  have tailPC : (step fetchLimb a).rip = (step fetchLimb b).rip := by
    rw [form.next_pc a frontS afterA, form.next_pc b frontT afterB, sameReadPC]
  have endEvents := pure_straight_events tailPC tailS tailT
    (fun op hit => by
      apply linear_mask
      rw [mask_expanded]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hit))
    (fun op hit state => by
      simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have readA : siteAccesses a fetchLimb = some [⟨false, limbAddress s i.val, 8⟩] := fetch s startS indexS
  have readB : siteAccesses b fetchLimb = some [⟨false, limbAddress t i.val, 8⟩] := fetch t startT indexT
  rw [mask_expanded, straightEvents_append, straightEvents_append, prefixEvents]
  change straightEvents indexCode t ++ straightEvents (fetchLimb :: tail) a =
    straightEvents indexCode t ++ straightEvents (fetchLimb :: tail) b
  simp only [straightEvents, readA, readB, sameReadPC, datum, Option.getD_some, endEvents]


end Crypto.X25519.Ladder.X86_64
