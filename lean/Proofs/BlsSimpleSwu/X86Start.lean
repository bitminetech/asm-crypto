import Proofs.BlsSimpleSwu.X86Square
import Proofs.BlsSimpleSwu.X86Mul
import Proofs.BlsSimpleSwu.X86Add
import Proofs.BlsSimpleSwu.X86CaptureReplay
import Proofs.BlsSimpleSwu.X86ScanReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp6Mul (Pair fromFp2 reduced)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)
open Crypto.BlsG2Uncompress.X86_64 (SquareRoom MulRoom)
open Crypto.BlsG1Uncompress.X86_64 (wrapper_replay_image)
open Crypto.BlsG1Neg.X86_64 (replay_observes)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def coefficient (i : Fin 3) : Pair :=
  if i = 0 then fromFp2 Aprime else if i = 1 then fromFp2 Bprime else fromFp2 Z

structure Initial (fast : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  gate : Gate fast base authority cpu
  pushes : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
    ⟨true, cpu.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p →
    canonical p = true ∧ authority.writable p
  scanRead : ScanReads authority (source base .denom cpu)
  normal : canonical (base + 285#64) = true
  canonical : reduced (parameter cpu)
  constants : ∀ i : Fin 3, value cpu cpu (.coeff i) = coefficient i
  squares : ∀ op : Square, SquareRoom fast authority (slots fast base op.site cpu)
  products : ∀ op : Times, MulRoom fast authority (slots fast base op.site cpu)
  sum : AddRoom fast (CallSite.denom.target fast base) authority (slots fast base .denom cpu)

def captured (s : Cpu) := execute capture s

theorem capture_state (c : Initial fast base) : LocalState base c.cpu (captured c.cpu) CallSite.squareU.start := by
  have state := capture_effect c.cpu c.live
  refine ⟨⟨state.pc.trans (by rw [c.pc]; rfl), state.live, state.stack, state.output,
    state.input, state.table⟩, fun _ _ => rfl, ?_⟩
  intro p outside
  have valid : (saveArea c.cpu).Valid :=
    regionSlice_valid _ 2312 48 c.gate.geometry.valid (by change _ ≤ 2360; decide)
  have apart : ¬(saveArea c.cpu).Contains p :=
    fun hit => outside (regionSlice_inside _ 2312 48 c.gate.geometry.valid (by change _ ≤ 2360; decide) _ hit)
  rw [save_region] at valid apart
  rw [captured, state.memory, ← frame_saved_memory .key c.cpu]
  exact frame_saved_outside .key c.cpu p (caller_outside_delta _ valid p apart)

theorem start_path (c : Initial fast base) :
    Path fast base c.authority c.cpu (captureEvents base (c.cpu.regs.get .rsp)) (captured c.cpu) := by
  obtain ⟨ev,path⟩ := wrapper_replay_image (capture_checked fast)
    (show c.cpu.rip = base + BitVec.ofNat 64 0 by rw [c.pc]; simp)
    c.gate.image c.gate.code (capture_grants _ _ c.live c.pushes) (capture_effect c.cpu c.live).live
  have trace := replay_observes path
  rw [capture_events _ c.live, c.pc] at trace
  rw [trace] at path
  exact .wrapper (profile_wrapper_linked path)

theorem LocalState.unchanged (h : LocalState base a s off) (g : Geometry a)
    (op : Operand) (apart : (Crypto.BlsSimpleSwu.X86_64.frame a).Disjoint (op.region (layout a))) :
    value a s op = value a a op := by
  have valid := Operand.valid g.layout_valid op
  rw [Operand.area] at valid
  apply congrArg BlsFp2Add.Coefficients.values
  apply BlsFp6Neg.fp2_bytes_agree _ _ valid
  intro p hit
  rw [← Operand.area] at hit
  simp only [byteView, Arm64.Memory.ofFn, h.frame p (fun e => apart p ⟨e,hit⟩)]

theorem coefficient_read (c : Initial fast base) (h : LocalState base c.cpu s off) (i : Fin 3) :
    value c.cpu s (.coeff i) = coefficient i := by
  refine (h.unchanged c.gate.geometry (.coeff i) ?_).trans (c.constants i)
  exact fun p pair => c.gate.geometry.outsideTable p
    ⟨pair.1,coeff_inside c.gate.geometry.layout_valid i pair.2⟩

theorem parameter_read (c : Initial fast base) (h : LocalState base c.cpu s off) :
    value c.cpu s .input = parameter c.cpu :=
  h.unchanged c.gate.geometry .input c.gate.geometry.outsideInput

#print axioms capture_state
#print axioms start_path
#print axioms LocalState.unchanged
#print axioms coefficient_read
#print axioms parameter_read

end Crypto.BlsSimpleSwu.X86_64
