import Proofs.KzgBatchInverse.X86Capture
import Proofs.KzgFrPow.X86SetupMemory
import Proofs.BlsG1Add.X86StandardPredicates

namespace Crypto.Kzg.BatchInverse.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrInverse.X86_64 (setAccumulator copyOne copies_one_effect insertedLiteral)
open Crypto.Kzg.FrPow.X86_64 (initialized_words
  inserted_pc inserted_regs inserted_live)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG1Neg (copyRegion)

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

def oneAddress (adx : Bool) (base : Val) := base + BitVec.ofInt 64 (oneDelta adx)
def selectOne (adx : Bool) : Instr :=
  ⟨.lea .q .rcx { ripRel := true, disp := BitVec.ofInt 64 (oneDelta adx - 30) },7⟩
def clear : Instr := ⟨.bin .xor .d (.reg .r13) (.reg .r13),3⟩

theorem setup_bytes (adx : Bool) :
    setup adx = [selectOne adx,setAccumulator] ++ copyOne ++ [clear] := by cases adx <;> decide +kernel

def selected (adx : Bool) (base : Val) (s : Cpu) : Cpu :=
  {s with regs := (s.regs.set .rcx (oneAddress adx base)).set .rdx (s.regs.get .rsp)
          rip := s.rip + 11#64}

theorem select_effect (adx : Bool) (s : Cpu) (base : Val) (pc : s.rip = base + 23#64)
    (live : s.ms = none) :
    execute [selectOne adx,setAccumulator] s = selected adx base s := by
  have place : 23#64 + (7#64 + BitVec.ofInt 64 (oneDelta adx - 30)) =
      BitVec.ofInt 64 (oneDelta adx) := by cases adx <;> decide +kernel
  have addr : s.rip + (7#64 + BitVec.ofInt 64 (oneDelta adx - 30)) = oneAddress adx base := by
    rw [pc,BitVec.add_assoc,place];rfl
  simp only [execute, List.foldl_cons, List.foldl_nil, selectOne,setAccumulator]
  rw [step_lea _ _ _ live rfl,step_lea _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [selected,Cpu.setReg,Cpu.setRip,Value.writeView_q,
    Ea.addr,Ea.offset,BitVec.add_assoc,addr,Regs.get_set_ne]

theorem clear_effect (s : Cpu) (live : s.ms = none) :
    step clear s =
      {s with
        regs := s.regs.set .r13 0
        rip := s.rip+3#64
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor+1}} := by
  rw [clear,step_xor_reg_reg .d .r13 .r13 live]
  simp [show Value.trunc .d 0#64 = 0#64 from rfl,show ∀ v, Value.writeView .d v 0#64 = 0#64 from fun _ => rfl]

structure Setup (adx : Bool) (base : Val) (s t : Cpu) : Prop where
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  source : t.regs.get .rbp = s.regs.get .rbp
  dest : t.regs.get .rbx = s.regs.get .rbx
  count : t.regs.get .r12 = s.regs.get .r12
  index : t.regs.get .r13 = 0#64
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rsp)
    (fun i => (byteView s.mem).read64 (oneAddress adx base + BitVec.ofNat 64 (8 * i))) 4
  pc : t.rip = base + 67#64

theorem setup_effect (adx : Bool) (base : Val) (s : Cpu) (pc : s.rip = base + 23#64)
    (live : s.ms = none) (src : (copyRegion (oneAddress adx base) 4).Valid)
    (dst : (copyRegion (s.regs.get .rsp) 4).Valid)
    (sep : (copyRegion (oneAddress adx base) 4).Disjoint (copyRegion (s.regs.get .rsp) 4)) :
    Setup adx base s (execute (setup adx) s) := by
  let u := selected adx base s
  have a : u.regs.get .rcx = oneAddress adx base := by simp (config := {decide := true}) [u,selected,Regs.get_set_ne,Regs.get_set_same]
  have b : u.regs.get .rdx = s.regs.get .rsp := by simp [u,selected,Regs.get_set_same]
  have h := initialized_words u (by rw [a];exact src) (by rw [b];exact dst) (by rw [a,b];exact sep)
  rw [a,b] at h
  rw [setup_bytes,execute_append,execute_append,select_effect adx s base pc live,copies_one_effect u live]
  change Setup adx base s (step clear (insertedLiteral u))
  rw [clear_effect _ ((inserted_live u).trans live)]
  constructor
  · exact live
  · rw [Regs.get_set_ne _ _ _ _ (by decide),inserted_regs _ _ (by decide)]
    simp (config := {decide := true}) [u,selected,Regs.get_set_ne]
  · rw [Regs.get_set_ne _ _ _ _ (by decide),inserted_regs _ _ (by decide)]
    simp (config := {decide := true}) [u,selected,Regs.get_set_ne]
  · rw [Regs.get_set_ne _ _ _ _ (by decide),inserted_regs _ _ (by decide)]
    simp (config := {decide := true}) [u,selected,Regs.get_set_ne]
  · rw [Regs.get_set_ne _ _ _ _ (by decide),inserted_regs _ _ (by decide)]
    simp (config := {decide := true}) [u,selected,Regs.get_set_ne]
  · simp [Regs.get_set_same]
  · exact h
  · change (insertedLiteral u).rip + 3#64 = _
    rw [inserted_pc];simp [u,selected,pc,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.X86_64
