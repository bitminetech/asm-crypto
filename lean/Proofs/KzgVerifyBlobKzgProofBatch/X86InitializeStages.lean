import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Records (Context Events)


structure Start (ctx : Context) (s : Cpu) : Prop extends Step ctx s where
  live : s.ms = none

def loadedArgs (s : Cpu) := execute payload s
def scaled (s : Cpu) := execute strides (loadedArgs s)
def stored (s : Cpu) := execute slots (scaled s)

theorem cpu_eq (s : Cpu) : cpu s = execute finish (stored s) := by
  unfold cpu ops stored scaled loadedArgs
  rw [execute_append,execute_append,execute_append]

attribute [local irreducible] loadedArgs scaled stored cpu
variable {ctx : Context} {s t : Cpu}

theorem Start.payload (h : Start ctx s) :
    let t := loadedArgs s
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.mem.readSize .q (s.regs.get .rsi + 8#64) + s.regs.get .rsi ∧
    t.regs.get .r12 = s.mem.readSize .q (s.regs.get .rdx + 8#64) + s.regs.get .rdx ∧
    t.regs.get .rax = s.mem.readSize .q (s.regs.get .rcx + 8#64) + s.regs.get .rcx ∧
    t.regs.get .r14 = s.regs.get .r14 + 8#64 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.rip = s.rip + 30#64 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp + 72#64) (s.mem.readSize .q (s.regs.get .rcx + 8#64) + s.regs.get .rcx) := by
  rw [loadedArgs]
  exact payload_effect s h.live

theorem Start.aliveA (h : Start ctx s) : (loadedArgs s).ms = none :=
  h.payload.2.2.2.2.2.2.2.2.2.1

theorem Start.strides (h : Start ctx s) :
    let t := scaled s
    Keep (loadedArgs s) t ∧ t.mem = (loadedArgs s).mem ∧ t.rip = (loadedArgs s).rip + 21#64 ∧
    t.regs.get .rax = (loadedArgs s).regs.get .r14 + 532480#64 ∧
    t.regs.get .rcx = (loadedArgs s).regs.get .r13 * 144#64 ∧
    t.regs.get .rdx = (loadedArgs s).regs.get .r13 <<< 5 := by
  rw [scaled]
  exact strides_effect (loadedArgs s) h.aliveA

theorem Start.aliveB (h : Start ctx s) : (scaled s).ms = none :=
  h.strides.1.2.2.2.2.2.2.2.trans h.aliveA

theorem Start.slots (h : Start ctx s) :
    let t := stored s
    Keep (scaled s) t ∧ t.mem = slotMem (scaled s) ∧ t.rip = (scaled s).rip + 60#64 ∧
    t.regs.get .rax = (scaled s).regs.get .rax + (scaled s).regs.get .rcx + (scaled s).regs.get .rcx + (scaled s).regs.get .rdx + (scaled s).regs.get .rdx + (scaled s).regs.get .rdx + (scaled s).regs.get .rdx + (scaled s).regs.get .rcx := by
  rw [stored]
  exact slots_effect (scaled s) h.aliveB

theorem Start.aliveC (h : Start ctx s) : (stored s).ms = none :=
  h.slots.1.2.2.2.2.2.2.2.trans h.aliveB

theorem Start.finish (h : Start ctx s) :
    let t := cpu s
    Keep (stored s) t ∧ t.rip = (stored s).rip + 26#64 ∧
    t.mem = ((stored s).mem.writeSize .q ((stored s).regs.get .rsp + 64#64)
      ((stored s).regs.get .rax + (stored s).regs.get .r13 * 160#64 + 88#64)).writeSize .q ((stored s).regs.get .rsp + 80#64) 0 := by
  rw [cpu_eq]
  exact finish_effect (stored s) h.aliveC


#print axioms Start.payload
#print axioms Start.strides
#print axioms Start.slots
#print axioms Start.finish
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
