import Proofs.KzgValidateG1.X86Capture
import Proofs.BlsKeyValidatePoint.X86Equal

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.KzgValidateG1.Image (x86PointDelta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority replay_observes observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses direct_call)

def pointLink (base : Val) : Val := base + 268#64

structure PointEntry (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = pointBase base
  link : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (pointLink base)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  input : t.regs.get .rdi = s.regs.get .rbx
  output : t.regs.get .rsi = s.regs.get .rbp
  live : t.ms = none

theorem call_point {adx : Bool} {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 257#64) (image : loaded (bytes adx) base s)
    (code : CodeAuthority (bytes adx) base rights) (live : s.ms = none)
    (stack : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ rights.writable p)
    (target : canonical (pointBase base) = true) :
    let args := execute pointArgs s
    let called := step pointCall args
    LinkedReplay (family adx base) rights s
      [(base + 257#64, move .rdi .rbx, []), (base + 260#64, move .rsi .rbp, []),
       (base + 263#64, pointCall, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] called ∧
      PointEntry base s called := by
  let args := execute pointArgs s
  change LinkedReplay _ _ _ _ (step pointCall args) ∧ PointEntry base s (step pointCall args)
  have eq : args = { s with
      regs := (s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rbp)
      rip := base + 263#64 } := by
    change step (move .rsi .rbp) (step (move .rdi .rbx) s) = _
    have firstLive : (step (move .rdi .rbx) s).ms = none := by
      rw [move_effect s .rdi .rbx live]; exact live
    rw [move_effect _ .rsi .rbp firstLive, move_effect s .rdi .rbx live]
    simp (config := {decide := true}) [pc, Regs.get_set_ne, BitVec.add_assoc]
  have argsPc : args.rip = base + 263#64 := by rw [eq]
  have argsSp : args.regs.get .rsp = s.regs.get .rsp := by
    rw [eq]
    simp (config := {decide := true}) [Regs.get_set_ne]
  have argsLive : args.ms = none := by rw [eq]; exact live
  have check : checkFragmentIn (bytes adx) 257 pointArgs = true := by cases adx <;> decide +kernel
  have grants : DataGrants rights pointArgs s := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  obtain ⟨_, run⟩ := wrapper_replay check pc image code grants argsLive
  have trace := replay_observes run
  have observed : observations pointArgs s =
      [(base + 257#64, move .rdi .rbx, []), (base + 260#64, move .rsi .rbp, [])] := by
    change (s.rip, _, _) :: ((step (move .rdi .rbx) s).rip, _, _) :: [] = _
    rw [move_effect s .rdi .rbx live]
    simp [move, pc, Cpu.setReg, Cpu.setRip,
      Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      BitVec.add_assoc]
  have front := (trace.trans observed) ▸ wrapper_link run
  have callGrants : PermittedAccesses rights args pointCall [⟨true, args.regs.get .rsp - 8#64, 8⟩] := by
    constructor
    · rintro _ ⟨i, hi, rfl⟩
      rw [argsPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply code.code
      change i < 5 at hi
      cases adx <;> change 263 + i < 283 <;> omega
    · intro a belongs p touched
      obtain rfl := List.mem_singleton.mp belongs
      rw [argsSp] at touched
      exact stack p touched
  have fetched : decodeAt decodeChunk (bytes adx) 263 = some pointCall := by cases adx <;> decide +kernel
  have launched := wrapper_step fetched (by decide) argsPc
    (front.keeps_code ⟨code.code, code.separate⟩ image) (.call _) argsLive rfl callGrants
  have jump : args.rip + 5#64 + BitVec.ofInt 64 (x86PointDelta - 268) = pointBase base := by
    rw [argsPc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have entry := direct_call args (BitVec.ofInt 64 (x86PointDelta - 268)) argsLive (jump.symm ▸ target)
  rw [argsPc, argsSp] at launched
  refine ⟨front.append launched, ?_⟩
  change PointEntry base s (step ⟨.call (.rel (BitVec.ofInt 64 (x86PointDelta - 268))), 5⟩ args)
  rw [entry, jump, eq]
  constructor <;> simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Cpu.writeMem, Size.bytes, Regs.get_set_same, Regs.get_set_ne, live, pointLink, BitVec.add_assoc]

end Crypto.KzgValidateG1.X86_64
