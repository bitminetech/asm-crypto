import Proofs.X25519Cswap.X86Serial
import Proofs.AES128CTR.X86SboxMultiplyReplay
import Proofs.AES128CTR.X86Literals
import Proofs.AES128CTR.X86PublicFragment
import Proofs.Poly1305.X86TraceFragment

namespace Crypto.X25519Cswap.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (Replay loaded CodeAuthority DataPermitted Readable Writable
  checkFragment scalarShape scalar_accesses fragment_replay execute_append execute_live_before)
open Crypto.X86_64 (DataByte Event ScalarLeaf AccessForm)
open Crypto.AES128CTR.X86_64 (ctrAccessForms ctr_scalar_accesses fixedOperands wordWindow word_window_grant
  data_read_of_region data_write_of_region PublicRegisters checkPublicFragment public_fragment public_accesses)

theorem image_checked : checkFragment instructions 0 code = true := by decide +kernel

structure Access (authority : Authority) (s : Cpu) : Prop extends Geometry s where
  leftRead : ∀ p, (fieldRegion (s.regs.get .rdi)).Contains p → Readable authority p
  rightRead : ∀ p, (fieldRegion (s.regs.get .rsi)).Contains p → Readable authority p
  leftWrite : ∀ p, (fieldRegion (s.regs.get .rdi)).Contains p → Writable authority p
  rightWrite : ∀ p, (fieldRegion (s.regs.get .rsi)).Contains p → Writable authority p
  returnRead : ∀ p, (returnRegion s).Contains p → Readable authority p

private theorem scalar_operations {op : Instr} (checked : (scalarShape op.op).isSome = true) : ScalarLeaf op := by
  obtain ⟨⟨form, same⟩, _⟩ := Option.isSome_iff_exists.mp checked
  exact ⟨form, same⟩

private theorem accesses_same (i : Instr) (s : Cpu) (allowed : ScalarLeaf i) :
    Crypto.AES128CTR.X86_64.ctrAccesses s i = Crypto.Poly1305.X86_64.localAccesses s i := by
  rw [ctr_scalar_accesses allowed, scalar_accesses allowed]

private theorem lower_grants (a : Authority) (ops : List Instr) (s : Cpu)
    (scalar : ops.all (fun i => (scalarShape i.op).isSome) = true)
    (grant : Crypto.AES128CTR.X86_64.DataGrants a ops s) :
    Crypto.Poly1305.X86_64.DataGrants a ops s := by
  induction ops generalizing s with
  | nil => exact trivial
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at scalar
    obtain ⟨⟨data, seen, allowed⟩, rest⟩ := grant
    exact ⟨⟨data, (accesses_same i s (scalar_operations scalar.1)).symm.trans seen, allowed⟩, ih _ scalar.2 rest⟩

private theorem field_grants (a : Authority) (s : Cpu) (access : Access a s) :
    Crypto.Poly1305.X86_64.DataGrants a body s := by
  apply lower_grants a body s (by decide +kernel)
  apply Crypto.AES128CTR.X86_64.DataGrants.of_fixed body s [.rdi, .rsi] (by decide +kernel)
  have ranges : body.all (fun i => ((ctrAccessForms i).getD []).all
      (fun f => wordWindow .rdi 32 false f || wordWindow .rsi 32 false f ||
        wordWindow .rdi 32 true f || wordWindow .rsi 32 true f)) = true := by decide +kernel
  intro instruction atSite form present
  have shape := List.all_eq_true.mp (List.all_eq_true.mp ranges instruction atSite) form present
  simp only [Bool.or_eq_true, or_assoc] at shape
  rcases shape with left | right | left | right
  · exact word_window_grant a s .rdi 32 false form left
      (fun off n => data_read_of_region a _ access.fields.leftValid access.leftRead off 8 n)
  · exact word_window_grant a s .rsi 32 false form right
      (fun off n => data_read_of_region a _ access.fields.rightValid access.rightRead off 8 n)
  · exact word_window_grant a s .rdi 32 true form left
      (fun off n => data_write_of_region a _ access.fields.leftValid access.leftWrite off 8 n)
  · exact word_window_grant a s .rsi 32 true form right
      (fun off n => data_write_of_region a _ access.fields.rightValid access.rightWrite off 8 n)

private theorem code_grants (a : Authority) (s : Cpu) (swap : Bool) (access : Access a s)
    (live : s.ms = none) (mask : s.regs.get .rdx = maskWord swap) :
    Crypto.Poly1305.X86_64.DataGrants a code s := by
  have shape : code = body ++ [⟨.ret, 1⟩] := rfl
  rw [shape, Crypto.Poly1305.X86_64.data_grants_append]
  refine ⟨field_grants a s access, ?_⟩
  let ready := execute body s
  have stack : ready.regs.get .rsp = s.regs.get .rsp := body_stack s swap live mask
  have retGrant : DataPermitted a ⟨false, ready.regs.get .rsp, 8⟩ := by
    rw [stack]
    simpa [returnRegion] using data_read_of_region a _ access.linkValid access.returnRead 0 8 (by change 0 + 8 ≤ 8; decide)
  refine ⟨⟨[⟨false, ready.regs.get .rsp, 8⟩], rfl, ?_⟩, trivial⟩
  intro access present
  obtain rfl := List.mem_singleton.mp present
  exact retGrant

theorem native {base : Val} (a : Authority) (s : Cpu) (swap : Bool) (access : Access a s)
    (pc : s.rip = base) (live : s.ms = none) (mask : s.regs.get .rdx = maskWord swap)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (imageLoaded : loaded instructions base s) (entry : CodeAuthority instructions base a) :
    ∃ events, Replay instructions base a s code events (execute code s) :=
  fragment_replay image_checked (by simpa using pc) imageLoaded entry
    (code_grants a s swap access live mask) (serial_result s swap access.toGeometry live mask target).live

private theorem observations_lower (ops : List Instr) (s : Cpu)
    (scalar : ops.all (fun i => (scalarShape i.op).isSome) = true) :
    Crypto.Poly1305.X86_64.observations ops s = Crypto.AES128CTR.X86_64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at scalar
    simp only [Crypto.Poly1305.X86_64.observations, Crypto.AES128CTR.X86_64.observations,
      accesses_same i s (scalar_operations scalar.1), ih _ scalar.2]

theorem public_trace {base : Val} {a b : Authority} {s t outS outT : Cpu} {left right : List Event}
    (one : Replay instructions base a s code left outS) (other : Replay instructions base b t code right outT)
    (same : PublicRegisters [.rdi, .rsi, .rsp] s t)
    (liveS : (execute code s).ms = none) (liveT : (execute code t).ms = none) : left = right := by
  have scalar : code.all (fun i => (scalarShape i.op).isSome) = true := by decide +kernel
  rw [one.observations_eq, other.observations_eq, observations_lower code s scalar, observations_lower code t scalar]
  have bodyShape : code = body ++ [⟨.ret, 1⟩] := rfl
  rw [bodyShape, execute_append] at liveS liveT
  obtain ⟨front, ready⟩ := public_fragment (ops := body) same (by decide +kernel)
    (execute_live_before [⟨.ret, 1⟩] _ liveS) (execute_live_before [⟨.ret, 1⟩] _ liveT)
  rw [bodyShape, Crypto.AES128CTR.X86_64.observations_append, Crypto.AES128CTR.X86_64.observations_append, front]
  have seen := public_accesses ready (⟨.ret, 1⟩ : Instr) (.scalar ⟨.ret, rfl⟩) (by decide +kernel)
  rw [Crypto.AES128CTR.X86_64.observations, Crypto.AES128CTR.X86_64.observations, ready.pc, seen]
  rfl

end Crypto.X25519Cswap.X86_64
