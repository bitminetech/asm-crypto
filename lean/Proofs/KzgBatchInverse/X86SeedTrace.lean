import Proofs.KzgBatchInverse.X86Seed

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


variable {c d : Context} {s t : Cpu}
open Crypto.Kzg.FrInverse.X86_64 (setAccumulator copyOne copies_one_effect)
open Crypto.Kzg.FrPow.X86_64 (copy_one_public inserted_pc)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)

theorem events_eq (code : List Instr) (s : Cpu) : parentTrace code s = publicEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [parentTrace,publicEvents,observes_eq,ih]

theorem select_public (adx : Bool) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace [selectOne adx,setAccumulator] s = parentTrace [selectOne adx,setAccumulator] t := by
  simp only [selectOne,parentTrace]
  rw [step_lea _ _ _ ls rfl,step_lea _ _ _ lt rfl]
  simp only [pc]
  rfl

private theorem index_clear_public (s t : Cpu) (pc : s.rip = t.rip) :
    parentTrace [clear] s = parentTrace [clear] t := by
  simp only [parentTrace,pc];rfl

theorem tail_public (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    parentTrace copyOne s ++ parentTrace [clear] (execute copyOne s) =
    parentTrace copyOne t ++ parentTrace [clear] (execute copyOne t) := by
  have eq : publicEvents copyOne s = publicEvents copyOne t := copy_one_public ls lt pc src dst
  rw [events_eq copyOne,events_eq copyOne,eq,
    copies_one_effect _ ls,copies_one_effect _ lt]
  apply congrArg (publicEvents copyOne t ++ ·)
  apply index_clear_public
  rw [inserted_pc,inserted_pc,pc]

theorem seed_public (same : Public c d) (h : Ready c s) (g : Ready d t)
    (a : Begun c s) (b : Begun d t) :
    parentTrace (setup c.adx) s = parentTrace (setup d.adx) t ∧ (parentTrace (setup c.adx) s).length ≤ 12 := by
  have pc : s.rip = t.rip := by rw [a.pc,b.pc,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [a.stack,b.stack,same.stack]
  have sb : s.rip = d.base + 23#64 := pc.trans b.pc
  have eq : parentTrace [selectOne d.adx,setAccumulator] s =
      parentTrace [selectOne d.adx,setAccumulator] t := select_public _ a.live b.live pc
  rw [same.adx]
  constructor
  · rw [setup_bytes,trace_cat,trace_cat,trace_cat,trace_cat,execute_append,execute_append,
      select_effect _ _ _ sb a.live,select_effect _ _ _ b.pc b.live,eq,List.append_assoc,List.append_assoc]
    apply congrArg (parentTrace [selectOne d.adx,setAccumulator] t ++ ·)
    apply tail_public (by exact a.live) (by exact b.live)
    · simp only [selected,pc]
    · rfl
    · exact sp
  · rw [setup_bytes];change 11 ≤ 12;decide

end Crypto.Kzg.BatchInverse.X86_64
