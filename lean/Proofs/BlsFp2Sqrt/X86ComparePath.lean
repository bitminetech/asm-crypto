import Proofs.BlsFp2Sqrt.X86CompareLoop
import Proofs.BlsFp2Sqrt.X86Flow

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)

def compareEvents (pc lhs rhs : Val) : List Event :=
  [(pc, compareLoad, [⟨false, lhs, 8⟩]), (pc+3#64, compareXor, [⟨false, rhs, 8⟩]),
    (pc+6#64, compareOr, []), (pc+9#64, advancePointer .rcx, []),
    (pc+13#64, advancePointer .rdx, []), (pc+17#64, decrement, []), (pc+20#64, repeatBranch, [])]

structure CompareGrants (authority : Authority) (s : Cpu) : Prop where
  left : DataPermitted authority ⟨false, s.regs.get .rcx, 8⟩
  right : DataPermitted authority ⟨false, s.regs.get .rdx, 8⟩

private theorem compare_load_observes (s : Cpu) :
    wrapperObserves s compareLoad = some [⟨false, s.regs.get .rcx, 8⟩] := by
  simp [compareLoad, wrapperObserves, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset]

private theorem compare_xor_observes (s : Cpu) :
    wrapperObserves s compareXor = some [⟨false, s.regs.get .rdx, 8⟩] := by
  simp [compareXor, wrapperObserves, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset]

theorem permitted_step {base : Val} (c : Invocation base) {s t : Cpu} {i : Instr} {off : Nat}
    {data : List DataAccess} {rest : List Instr} {events : List Event} (pc : s.rip = base+BitVec.ofNat 64 off)
    (live : s.ms = none) (seen : wrapperObserves s i = some data)
    (rights : ∀ a ∈ data, DataPermitted c.authority a) (fits : off+i.len ≤ byteLength instructionBytes)
    (tail : AllowedPacket base c.authority (off+i.len) rest (step i s) events t) :
    AllowedPacket base c.authority off (i::rest) s ((s.rip, i, data)::events) t :=
  ⟨data, events, pc, live, seen, ⟨fetch_rights c pc fits, rights⟩, rfl, tail⟩

set_option maxRecDepth 18000 in
theorem compare_allowed {base : Val} (c : Invocation base) {s : Cpu} (off : Nat) (pc : s.rip = base+BitVec.ofNat 64 off)
    (live : s.ms = none) (rights : CompareGrants c.authority s) (endAt : off+22 ≤ byteLength instructionBytes) :
    AllowedPacket base c.authority off comparePacket s (compareEvents s.rip (s.regs.get .rcx) (s.regs.get .rdx))
      (comparisonIteration s) := by
  let a := step compareLoad s
  let b := step compareXor a
  let d := step compareOr b
  let e := step (advancePointer .rcx) d
  let f := step (advancePointer .rdx) e
  let g := step decrement f
  have pA : a.rip = s.rip+3#64 := congrArg Cpu.rip (compare_load_effect s live)
  have aLive : a.ms = none := (congrArg Cpu.ms (compare_load_effect s live)).trans live
  have aRight : a.regs.get .rdx = s.regs.get .rdx := by
    rw [show a = _ from compare_load_effect s live]
    exact Regs.get_set_ne _ .r8 .rdx _ (by decide)
  have pB : b.rip = s.rip+6#64 := by
    rw [show b = _ from compare_xor_effect a aLive]
    change a.rip+3#64 = _
    rw [pA, BitVec.add_assoc]
    rfl
  have bLive : b.ms = none := (congrArg Cpu.ms (compare_xor_effect a aLive)).trans aLive
  have pD : d.rip = s.rip+9#64 := by
    rw [show d = _ from compare_or_effect b bLive]
    change b.rip+3#64 = _
    rw [pB, BitVec.add_assoc]
    rfl
  have dLive : d.ms = none := (congrArg Cpu.ms (compare_or_effect b bLive)).trans bLive
  have pE : e.rip = s.rip+13#64 := by
    rw [show e = _ from compare_add_effect d .rcx dLive]
    change d.rip+4#64 = _
    rw [pD, BitVec.add_assoc]
    rfl
  have eLive : e.ms = none := (congrArg Cpu.ms (compare_add_effect d .rcx dLive)).trans dLive
  have pF : f.rip = s.rip+17#64 := by
    rw [show f = _ from compare_add_effect e .rdx eLive]
    change e.rip+4#64 = _
    rw [pE, BitVec.add_assoc]
    rfl
  have fLive : f.ms = none := (congrArg Cpu.ms (compare_add_effect e .rdx eLive)).trans eLive
  have pG : g.rip = s.rip+20#64 := by
    rw [show g = _ from decrement_state f fLive]
    change f.rip+3#64 = _
    rw [pF, BitVec.add_assoc]
    rfl
  have gLive : g.ms = none := (congrArg Cpu.ms (decrement_state f fLive)).trans fLive
  have address (n : Nat) : s.rip+BitVec.ofNat 64 n = base+BitVec.ofNat 64 (off+n) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have width (n : Nat) (h : n ≤ 22) : off+n ≤ byteLength instructionBytes := by omega
  have permitA : ∀ z ∈ ([⟨false, s.regs.get .rcx, 8⟩] : List DataAccess), DataPermitted c.authority z :=
    fun _ h => (List.mem_singleton.mp h).symm ▸ rights.left
  have permitB : ∀ z ∈ ([⟨false, a.regs.get .rdx, 8⟩] : List DataAccess), DataPermitted c.authority z := by
    rw [aRight]
    exact fun _ h => (List.mem_singleton.mp h).symm ▸ rights.right
  have empty : ∀ z ∈ ([] : List DataAccess), DataPermitted c.authority z := by simp
  have last : AllowedPacket base c.authority (off+20) [repeatBranch] g [(g.rip, repeatBranch, [])]
      (comparisonIteration s) :=
    permitted_step c (pG.trans (address 20)) gLive (by rfl) empty (width 22 (by decide)) ⟨rfl,rfl⟩
  have beforeLast := permitted_step c (pF.trans (address 17)) fLive (i := decrement)
    (by rfl) empty (width 20 (by decide)) last
  have incB := permitted_step c (pE.trans (address 13)) eLive (i := advancePointer .rdx)
    (by rfl) empty (width 17 (by decide)) beforeLast
  have incA := permitted_step c (pD.trans (address 9)) dLive (i := advancePointer .rcx)
    (by rfl) empty (width 13 (by decide)) incB
  have or1 := permitted_step c (pB.trans (address 6)) bLive (i := compareOr)
    (by rfl) empty (width 9 (by decide)) incA
  have xor1 := permitted_step c (pA.trans (address 3)) aLive
    (compare_xor_observes a) permitB (width 6 (by decide)) or1
  have load1 := permitted_step c pc live (compare_load_observes s) permitA (width 3 (by decide)) xor1
  rw [pA, pB, pD, pE, pF, pG, aRight] at load1
  exact load1

theorem compare_linked {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c s)
    (off : Nat) (site : off = 137 ∨ off = 395) (pc : s.rip = base+BitVec.ofNat 64 off)
    (live : s.ms = none) (rights : CompareGrants c.authority s) :
    LinkedReplay (family base) c.authority s (compareEvents s.rip (s.regs.get .rcx) (s.regs.get .rdx)) (comparisonIteration s) := by
  have code : CodePacket off comparePacket := by
    rcases site with rfl|rfl
    · exact compare_image.1
    · exact compare_image.2
  have endAt : off+22 ≤ byteLength instructionBytes := by rcases site with rfl|rfl <;> first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel
  exact wrapper_run c code (loaded_wrapper_view (ctx.loaded .wrapper)) (compare_allowed c off pc live rights endAt)

end Crypto.BlsFp2Sqrt.X86_64
