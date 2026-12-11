import Proofs.X25519.X86TopStep

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event linear)
open Crypto.X25519.Mul.Standard.X86_64 (publicEvents pure_observe)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loaded CodeAuthority localAccesses operation_checked)
open Crypto.Keccak256 (byteLength)

theorem site_bound {off : Nat} {i : Instr} (parsed : decodeAt off = some i) : off < 2 ^ 64 := by
  obtain ⟨site⟩ := decoded_bytes parsed
  have size := congrArg byteLength site.partition
  have atStart : off = byteLength site.before := by simpa using site.address
  have length : byteLength instructions = 1102 := by decide +kernel
  rw [length] at size
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at size
  have bound : byteLength site.before ≤ 1102 := by unfold byteLength; omega
  omega

private def PreparationInstruction (i : Instr) : Prop :=
  (∃ n slot, i = loadAddress n slot) ∨ i = setupMask

private theorem preparation_valid (a : Arguments) (i : Instr) (inside : i ∈ prepare a) :
    PreparationInstruction i := by
  unfold prepare at inside
  rcases List.mem_append.mp inside with left | right
  · split at left
    · rw [List.mem_reverse] at left
      obtain ⟨⟨slot, n⟩, _, rfl⟩ := List.mem_map.mp left
      exact .inl ⟨n, slot, rfl⟩
    · obtain ⟨⟨slot, n⟩, _, rfl⟩ := List.mem_map.mp left
      exact .inl ⟨n, slot, rfl⟩
  · right
    by_cases mask : a.swapMask = true <;> simpa [mask] using right

private theorem preparation_step {i : Instr} (kind : PreparationInstruction i) (s : Cpu) (live : s.ms = none) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len ∧ (step i s).mem = s.mem ∧ (step i s).ms = none ∧
      localAccesses s i = some [] ∧ Crypto.Poly1305.X86_64.LocalForm i := by
  rcases kind with ⟨index, slot, rfl⟩ | rfl
  · rw [load_address s index slot live]
    exact ⟨rfl, rfl, live, rfl, operation_checked rfl⟩
  · rw [setup_mask s live]
    exact ⟨rfl, rfl, live, rfl, operation_checked rfl⟩

set_option maxRecDepth 8192 in
private theorem preparation_replay {base : Val} {scope : BorrowScope} {a : Authority}
    {s : Cpu} {off : Nat} {ops : List Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (decoded : checkSetup off ops = true)
    (types : ∀ i ∈ ops, PreparationInstruction i) (code : loaded instructions base s)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (rights : CodeAuthority instructions base a) (live : s.ms = none) :
    NativeReplay base scope a s (publicEvents ops s) (execute ops s) := by
  induction ops generalizing off s with
  | nil => exact .nil _
  | cons op tail ih =>
    have check : (decide (decodeAt off = some op) && checkSetup (off + op.len) tail) = true := decoded
    obtain ⟨parsed, later⟩ := Bool.and_eq_true_iff.mp check
    have site : decodeAt off = some op := of_decide_eq_true parsed
    obtain ⟨nextPC, mem, awake, observed, form⟩ := preparation_step (types op (by simp)) s live
    let next := step op s
    have code' : loaded instructions base next := by
      have mem' : next.mem = s.mem := mem
      simpa only [Crypto.Poly1305.X86_64.loaded, mem'] using code
    have nextPos : next.rip = base + BitVec.ofNat 64 (off + op.len) := by
      rw [show next.rip = _ from nextPC, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have after := ih nextPos later (fun i hi => types i (List.mem_cons_of_mem op hi)) code' awake
    have native := main_step pc (site_bound site) site code held rights live (observed_site observed)
      (local_effect form live observed) (fun _ empty => nomatch empty)
    have equal : publicEvents (op :: tail) s = (s.rip, op, []) :: publicEvents tail (step op s) := by
      simp only [publicEvents, observed, Option.getD_some]
    rw [equal]
    exact native.append after

def invocationEvents (i : Fin 24) (s : Cpu) : List Event :=
  publicEvents (prepare (argumentsAt i)) s ++
    [((atCall i s).rip, callOp i, [⟨true, (atCall i s).regs.get .rsp - 8#64, 8⟩])]

theorem invocation_events_agree {base : Val} {a b : Authority} {s t : Cpu} (i : Fin 24)
    (beginS : s.rip = base + BitVec.ofNat 64 (prepareOffset i))
    (beginT : t.rip = base + BitVec.ofNat 64 (prepareOffset i))
    (left : WorkReady base a s) (right : WorkReady base b t)
    (sameStack : s.regs.get .rsp = t.regs.get .rsp) :
    invocationEvents i s = invocationEvents i t := by
  have liveS := (site_argument_effect i s left.live).live
  have liveT := (site_argument_effect i t right.live).live
  have pc := beginS.trans beginT.symm
  have front : publicEvents (prepare (argumentsAt i)) s = publicEvents (prepare (argumentsAt i)) t :=
    pure_observe (fun insn hit state => by
      rcases preparation_valid _ insn hit with ⟨_, _, rfl⟩ | rfl <;> rfl)
      (List.all_eq_true.mpr (fun insn hit => by
        rcases preparation_valid _ insn hit with ⟨_, _, rfl⟩ | rfl <;> rfl)) pc liveS liveT
  have pcEnd := (at_call_pc i left.live beginS).trans (at_call_pc i right.live beginT).symm
  have stackEnd : (atCall i s).regs.get .rsp = (atCall i t).regs.get .rsp :=
    (site_argument_effect i s left.live).stack.trans
      (sameStack.trans (site_argument_effect i t right.live).stack.symm)
  rw [invocationEvents, invocationEvents, front, pcEnd, stackEnd]

theorem native_call {base : Val} {scope : BorrowScope} {a : Authority}
    {s : Cpu} (i : Fin 24) (pc : s.rip = base + BitVec.ofNat 64 (prepareOffset i))
    (ready : WorkReady base a s)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (target : canonical (calleeAddress base i) = true) :
    NativeReplay base scope a s (invocationEvents i s) (called i s) := by
  let front := atCall i s
  have args := exact_arguments i
  have out := site_argument_effect i s ready.live
  have pos := at_call_pc i ready.live pc
  have topCode : loaded instructions base front := by
    have mem : front.mem = s.mem := out.memory
    simpa only [Crypto.Poly1305.X86_64.loaded, mem] using ready.images.top
  have exactSite : decodeAt (callOffset i) = some (callOp i) := by
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp args).2
  have prepareTrace := preparation_replay pc (Bool.and_eq_true_iff.mp args).1
    (fun op h => preparation_valid (argumentsAt i) op h) ready.images.top held ready.images.topRights ready.live
  have aim : canonical (front.rip + 5#64 + disp i) = true := by
    rw [show front.rip = _ from pos, call_address]
    exact target
  have operands : ∀ e ∈ ([⟨true, front.regs.get .rsp - 8#64, 8⟩] : List DataAccess),
      ∀ p, Crypto.X86_64.DataByte e p → canonical p = true ∧
        (if e.write then a.writable p else a.readable p) := by
    intro e inList p hp
    obtain rfl := List.mem_singleton.mp inList
    rcases hp with ⟨k, fit, rfl⟩
    rw [show front.regs.get .rsp = s.regs.get .rsp from out.stack]
    have allow := ready.stack.link_byte k fit
    exact ⟨allow.1, allow.2.2⟩
  have transfer := main_step pos (site_bound exactSite) exactSite topCode held ready.images.topRights out.live
    (observed_site rfl) (direct_effect front (disp i) out.live aim) operands
  exact prepareTrace.append transfer

end Crypto.X25519.Ladder.X86_64
