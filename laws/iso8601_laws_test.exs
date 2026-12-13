defmodule Pealist.Iso8601LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Pealist.Internal.Iso8601

  def calendar_roundtrip?(z) do
    {y, m, d} = Iso8601.civil_from_days(z)

    m >= 1 and m <= 12 and d >= 1 and d <= Iso8601.days_in_month(y, m) and
      Iso8601.days_from_civil(y, m, d) === z
  end

  laws "Pealist ISO-8601 proleptic Gregorian calendar",
    options: [maxHeartbeats: 1_000_000] do
    postlude("postlude/iso8601")

    law(leap_year_periodic_400(y),
      requires: is_integer(y),
      ensures: Iso8601.leap_year?(y + 400) === Iso8601.leap_year?(y),
      proof: ~LEAN"""
      exact leap_year_periodic_400_proof y requires
      """
    )

    law(gregorian_calendar_roundtrip(z),
      requires: is_integer(z),
      ensures: calendar_roundtrip?(z),
      proof: ~LEAN"""
      exact gregorian_calendar_roundtrip_proof z requires
      """
    )
  end
end
