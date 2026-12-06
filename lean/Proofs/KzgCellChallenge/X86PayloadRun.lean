import Proofs.KzgCellChallenge.X86PayloadPath

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice)

open Crypto.HMACSHA256.X86_64 (copyEvents)

def payloadEvents (proof : Bool) (s : Cpu) :=
  let t := payloadStart proof s
  eventsFor (if proof then prepareProof else preparePayload) s ++
    copyEvents t.rip (t.regs.get .rsi) (t.regs.get .rdi) (recordPayload proof).count

def payloadDone (proof : Bool) (s : Cpu) := payloadCopied proof (payloadStart proof s)

structure PayloadDone {image : Image} {base : Val} (c : Invocation image base)
    (i : Fin c.args.entries.size) (proof : Bool) (s out : Cpu) : Prop where
  view : View c out.mem
  live : out.ms = none
  df : out.flags.df = false
  pc : out.rip = base + (if proof then 253#64 else 238#64)
  dest : out.regs.get .rdi =
    c.cpu.regs.get .rdx + BitVec.ofNat 64 (recordOffset c.args i.val + (if proof then 2112 else 2064))
  reg : ∀ r : GPR, r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → out.regs.get r = s.regs.get r
  bytes : ByteSpan (byteView out.mem)
    (c.cpu.regs.get .rdx + BitVec.ofNat 64 (payloadOffset c.args i.val proof)) (payloadBytes i proof)
  outside : ∀ p, ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) (payloadOffset c.args i.val proof)
    (payloadStride proof)).Contains p → out.mem.read p = s.mem.read p

theorem run_payload {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (request : s.regs.get .rbp = c.request.base)
    (i : Fin c.args.entries.size) (idx : s.regs.get .r15 = BitVec.ofNat 64 i.val) (proof : Bool)
    (dest : s.regs.get .rdi = c.cpu.regs.get .rdx + BitVec.ofNat 64 (recordOffset c.args i.val +
      if proof then 2064 else 0))
    (pc : s.rip = base + (if proof then 238#64 else 216#64)) (live : s.ms = none)
    (df : s.flags.df = false) (code : loaded (chunks image) base s) :
    ∃ out events, LinkedReplay (family image base) c.authority s events out ∧
      PayloadDone c i proof s out ∧ events = payloadEvents proof s := by
  let t := payloadStart proof s
  let out := payloadDone proof s
  obtain ⟨events, prepare, shape⟩ := payload_prepared proof pc live request code
  obtain ⟨nextPC, src, dst, count, memory, active, direction⟩ := payload_entry view request i idx proof dest pc live df
  have viewT : View c t.mem := memory.symm ▸ view
  obtain ⟨copy, moved⟩ := payload_copy viewT i proof src dst nextPC count active direction
    (prepare.keeps_code c.wrapper_authority code)
  have after : out.rip = t.rip + 2#64 := moved.result.next
  have step : out.regs.get .rdi = t.regs.get .rdi + BitVec.ofNat 64 (recordPayload proof).count :=
    moved.result.destination
  refine ⟨out, _, prepare.append copy, ⟨moved.view, moved.result.live,
    (congrArg Flags.df moved.result.flags).trans direction, ?_, ?_, ?_, moved.bytes, ?_⟩, ?_⟩
  · rw [after, nextPC, BitVec.add_assoc]
    cases proof <;> rfl
  · rw [step, dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases proof <;> rfl
  · intro r nsi ndi ncx
    have unchanged : out.regs.get r = t.regs.get r := moved.result.other r nsi ndi ncx
    exact unchanged.trans (payload_register s live proof r ndi nsi ncx)
  · intro p away
    exact (moved.outside p away).trans (congrArg (fun m : Mem => m.read p) memory)

  · unfold payloadEvents
    rw [shape]

end Crypto.Kzg.CellChallenge.X86_64
