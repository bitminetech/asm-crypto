import Proofs.KzgBatchInverse.X86Reserve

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


open Crypto.X86_64 (byteView_read64)

def Live (s : Cpu) := s.ms = none

structure Begun (c : Context) (s : Cpu) : Prop where
  live : Live s
  stack : s.regs.get .rsp = c.frame.low
  dest : s.regs.get .rbx = c.req.dest.base
  source : s.regs.get .rbp = c.req.source.base
  count : s.regs.get .r12 = BitVec.ofNat 64 c.req.count
  pc : s.rip = c.base + 23#64
  memory : view s = savedMemory c.entry

variable {c : Context} {s t : Cpu}

theorem setup_ok (adx : Bool) : checkFragment adx 23 (setup adx) = true := by
  cases adx <;> decide +kernel

theorem Ready.beginning (h : Ready c c.entry) (live : Live c.entry) :
    Begun c (reserved c.entry) := by
  have cnt := Layout.length_read (c := c) h.layout
  have e := initial_effect c.entry live
  refine ⟨e.live,e.stack,e.dest,e.source,?_,e.pc,congrArg byteView e.memory⟩
  rw [reserved,capture,e.count,byteView_read64]
  exact cnt

theorem Ready.reserve (h : Ready c c.entry) (live : Live c.entry) :
    c.Path c.entry (parentTrace capture c.entry) (reserved c.entry) ∧
    Active c (reserved c.entry) ∧ Begun c (reserved c.entry) := by
  have b := h.beginning live
  have path : c.Path c.entry (parentTrace capture c.entry) (reserved c.entry) :=
    .main (fragment_replay (capture_ok c.adx) (by simp [Context.base]) h.code h.rights (h.captureRights live) b.live)
  have away : Outside c.frame.area (view c.entry) (view (reserved c.entry)) := by
    rw [b.memory];exact saved_outside c.entry h.layout.good
  refine ⟨path,⟨h.next path (.stack away),?_⟩,b⟩
  intro p _
  exact congrArg (fun m : Arm64.Memory => m.cells p) b.memory

end Crypto.Kzg.BatchInverse.X86_64
