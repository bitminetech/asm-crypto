import Proofs.Ed25519ScalarReduce.X86Invocation
import Proofs.X86_64.LinkedExecution

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses direct_call)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (DataByte MemoryEffect ObservedByte ReadsAgree platformState read64_write64)
open Crypto.X86_64.FieldReplay (decodeAt fetch_loaded loaded)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.Kzg.FrMul.X86_64 (LocalForm dataAccesses local_accesses_overlay)
open Crypto.SHA512Block.X86_64 (seedCall seedDecode)

inductive Form : Instr → Prop where
  | ordinary {op : Instr} : LocalForm op → Form op
  | call (disp : Val) : Form (seedCall disp)

def observes (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .call (.rel _) => some [⟨true, s.regs.get .rsp - 8#64, 8⟩]
  | _ => dataAccesses s i

theorem observes_local {s : Cpu} {i : Instr} (form : LocalForm i) :
    observes s i = dataAccesses s i := by
  rcases i with ⟨op, len⟩
  cases op <;> try rfl
  rename_i target
  cases target <;> try rfl
  cases form with
  | base core =>
    cases core with
    | scalar legal =>
      obtain ⟨layout, exactOp⟩ := legal
      cases layout <;> cases exactOp
    | select _ _ _ _ _ shape => cases shape
    | selectRegister _ _ _ _ shape => cases shape
  | product _ _ shape => cases shape
  | factor _ _ _ _ shape => cases shape

private theorem observes_stable (s : Cpu) (m : Mem) (i : Instr) :
    observes {s with mem := m} i = observes s i := by
  unfold observes
  split
  · rfl
  · exact local_accesses_overlay s m i

private theorem Form.platform {i : Instr} (form : Form i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | ordinary kind => exact kind.platform live
  | call d =>
    simp [seedCall, step, Cpu.stopped, live, platformState, Cpu.halt, Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem]
    split <;> simp_all

private theorem Form.memory {i : Instr} (form : Form i) (s : Cpu) (other : Mem) (data : List DataAccess)
    (live : s.ms = none) (seen : observes s i = some data) (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | ordinary kind =>
    rw [observes_local kind] at seen
    exact Crypto.Kzg.FrMul.X86_64.memory_effect _ _ _ _ kind live seen reads
  | call d =>
    by_cases addressed : canonical (s.rip + 5#64 + d) = true
    · rw [show step (seedCall d) s = _ from direct_call s d live addressed,
        show step (seedCall d) {s with mem := other} = _ from direct_call {s with mem := other} d live addressed]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at seen
      obtain rfl := Option.some.inj seen
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [seedCall, step, Cpu.stopped, live, Cpu.halt, addressed, MemoryEffect.apply]

def Text.decoder : Text → Array UInt8 → Option Instr
  | .entry | .multiply => Crypto.Kzg.FrMul.X86_64.decodeChunk
  | .addition => Crypto.P256.ModAdd.X86_64.decodeChunk

def family (base : Val) : Family Text where
  bytes := Text.bytes
  address := Text.address base
  decoder := Text.decoder
  form _ := Form
  observes _ := observes
  observes_overlay _ := observes_stable
  memory_effect := Form.memory
  platform := Form.platform

abbrev LinkedRun (base : Val) (auth : Authority) := LinkedReplay (family base) auth

theorem Invocation.code_rights {base : Val} (call : Invocation base) (text : Text) :
    CodeAuthority text.bytes (text.address base) call.authority :=
  ⟨fun j bound => call.codeAccess text _ (caller_region_contains_offset _ (call.codeValid text) j bound),
    call.codeReadOnly⟩

theorem Invocation.code_protected {base : Val} (call : Invocation base) (text : Text) (off : Nat)
    (bound : off < byteLength text.bytes) :
    (scopeAt base call.cpu).protected (text.address base + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨text, caller_region_contains_offset _ (call.codeValid text) off bound⟩)

theorem lift_multiply {base : Val} {authority : Authority} {s out : Cpu} {ops : List Instr} {events}
    (run : Crypto.X86_64.LocalReplay.Replay Text.multiply.bytes (Text.multiply.address base) authority s ops events out) :
    LinkedRun base authority s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched legal event grants _ ih =>
    exact .step (r := Text.multiply) live fetched (.ordinary legal) ((observes_local legal).trans event) grants ih

end Crypto.Ed25519.ScalarReduce.X86_64
