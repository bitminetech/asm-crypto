import Proofs.KzgFk20.X86Exit
import Proofs.KzgFk20.X86Capture
import Proofs.KzgFk20.X86Calls
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_write)
open Crypto.Kzg.BatchInverse (Stack Outside)
open Crypto.Kzg.G1Lincomb (FrameFit)
open Crypto.HMACSHA256.ARM64 (writeWords_outside frameMem)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (data_grants_append execute_append callerEnter caller_enter_execution
  entered_caller_state loadWord move move_effect localAccesses)
open Crypto.HMACSHA256.X86_64 (saveRegister savedBase)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved)

namespace Session
variable {w : Session} {b b' : Bool}

structure Initial (w : Session) (b : Bool) (s : Cpu) : Prop where
  site : s.rip = w.base
  frame : w.frame = layoutAt s
  request : w.req = request s
  live : s.ms = none
  ready : w.Ready b s

theorem Initial.layout (h : w.Initial b s) : Layout w.req (layoutAt s) := h.frame ▸ w.layout

theorem Initial.saveArea (h : w.Initial b s) (p : BitVec 64) (hp : (layoutAt s).savedArea.Contains p) :
    w.frame.area.Contains p := w.layout.saved p (by rw [h.frame];exact hp)

theorem saved_frame (s : Cpu) (space : FrameFit (layoutAt s)) :
    Outside (layoutAt s).savedArea (byteView s.mem) (byteView (pushedMemory s 6)) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  have eq := Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p delta
  rw [Crypto.HMACSHA256.X86_64.frame_saved_memory] at eq
  simp only [byteView,Arm64.Memory.ofFn,eq]



theorem Initial.outside (h : w.Initial b s) : Outside w.frame.area (view s) (savedMemory s) :=
  (saved_frame _ h.layout.good).widen h.saveArea

private theorem push_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      canonical p = true ∧ a.writable p) :
    Grants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot more ih =>
    let inst : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have effect : X86.step inst s = saveRegister s slot := by
      change X86.step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    change Grants a (inst :: _) s
    refine ⟨⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], rfl, ?_⟩, ?_⟩
    · intro access hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, hj, rfl⟩ := inside
      exact safe 0 (by simp) j hj rfl
    · rw [effect]
      apply ih (saveRegister s slot) (by exact live)
      intro i hi j hj aligned
      have next := safe (i + 8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister, Regs.get_set_same, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] using next

theorem capture_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p)
    : Grants a capture s := by
  rw [capture_bytes,grants_append]
  refine ⟨?_,⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩⟩
  rw [callerEnter,grants_append]
  refine ⟨push_grants _ _ _ live ?_,⟨⟨[],rfl,by simp⟩,trivial⟩⟩
  intro i fits j byte aligned
  change i < 48 at fits
  have tight : i ≤ 40 := by omega
  have address : s.regs.get .rsp-BitVec.ofNat 64 (i+8)+BitVec.ofNat 64 j =
      (entrySaved s).base+BitVec.ofNat 64 (40 - i + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [entrySaved,savedBase,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod]
    omega
  rw [address]
  apply write
  exact caller_region_contains_offset _ valid _ (by change 40 - i + j < 48; omega)

theorem Initial.captureRights (h : w.Initial b s) (live : s.ms = none) :
    Grants (w.auth b) capture s := by
  have eq : entrySaved s = (layoutAt s).savedArea := by rw [h.layout.good.saved_eq];rfl
  apply capture_grants _ _ live
  · rw [eq];exact save_valid h.layout.good
  · rw [eq];exact fun p hp => h.ready.write p (.inr (h.saveArea p hp))

def captured (s : Cpu) := execute capture s
def entryEvents (s : Cpu) := parentTrace capture s

theorem Initial.reserve (h : w.Initial b s) :
    w.Parent b s (entryEvents s) (captured s) ∧
    Initialized s (captured s) ∧ w.Ready b (captured s) ∧
    Outside w.frame.area (view s) (view (captured s)) := by
  have init := initial_effect s h.live
  have checked := (fragments w.adx).setupOK
  rw [setup_split] at checked
  have path := h.ready.path checked (by simp [h.site,word]) (h.captureRights h.live) init.live
  refine ⟨path,init,h.ready.keep path,?_⟩
  have equal : view (captured s) = savedMemory s := by
    unfold view captured
    rw [init.memory];rfl
  rw [equal]
  exact h.outside

theorem Initial.held (h : w.Initial b s) (init : Initialized s t) : Held w.req w.frame t := by
  rw [h.frame,h.request]
  exact ⟨init.stack,init.live,init.settings,init.coeff,init.work,init.result,init.proofs⟩

#print axioms Initial.reserve

end Session

end Crypto.Kzg.Fk20.X86_64
