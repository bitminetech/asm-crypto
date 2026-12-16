import Proofs.KzgFft.X86Finish

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state execute_append)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
def pointers (adx : Bool) := (setupOps adx).drop 7
theorem capture_bytes (adx : Bool) : setup adx = callerEnter 88#64 4 ++ pointers adx := by
  cases adx <;> decide +kernel
def strideAt (c : Context) := c.base + BitVec.ofInt 64 (strideDelta c.adx)
def Live (s : Cpu) := s.ms = none
def entryEvents (c : Context) := parentTrace (setup c.adx) c.entry

structure Initialized (c : Context) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = c.frame.low
  vals : s.regs.get .rbx = c.req.vals
  size : s.regs.get .rbp = (savedMemory c.entry).read64 c.req.count
  roots : s.regs.get .r12 = c.req.table
  flag : s.regs.get .r13 = (savedMemory c.entry).read64 c.req.flag
  state : s.regs.get .rdi = c.req.vals
  count : s.regs.get .rsi = c.req.count
  stride : s.regs.get .rdx = strideAt c
  memory : view s = savedMemory c.entry
  pc : s.rip = c.base + 33#64
  live : Live s

theorem initial_effect (c : Context) (live : c.entry.ms = none) : Initialized c (captured c) := by
  unfold captured
  rw [capture_bytes,execute_append,caller_enter_execution _ _ _ live]
  obtain ⟨alive,atMoves,registers,memory⟩ := entered_caller_state c.entry 88#64 4
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have fix : 33#64 + BitVec.ofInt 64 (strideDelta c.adx - 33) = BitVec.ofInt 64 (strideDelta c.adx) := by
    cases c.adx <;> decide +kernel
  constructor <;>
    simp (config := {decide := true}) (disch := first | exact alive.trans live | exact live | decide | rfl)
      [pointers,setupOps,execute,step_mov_reg_reg,step_mov_reg_mem,step_lea,alive,live,atMoves,registers,
       memory,Regs.get_set_same,Regs.get_set_ne,Crypto.Poly1305.X86_64.callerStack,BitVec.sub_sub,BitVec.add_assoc,
       view,savedMemory,Crypto.X86_64.byteView_read64,Live,strideAt,Context.req,request,Context.base,Context.frame,
       layoutAt,Stack.low,fromReg,Ea.addr,Ea.offset,Cpu.setReg,Cpu.setRip,Cpu.getReg,Cpu.readMem,Value.writeView,
       Value.trunc,Size.mask,full,fix]

#print axioms initial_effect
end Crypto.Kzg.Fft.X86_64
