defmodule Pealist.MixProject do
  use Mix.Project

  @version "0.3.5"
  @source_url "https://github.com/ausimian/pealist"

  def project do
    [
      app: :pealist,
      version: System.get_env("VERSION_OVERRIDE", @version),
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
      start_permanent: Mix.env() == :prod,
      consolidate_protocols: Mix.env() != :test,
      description:
        "Pure Elixir encoder/decoder for Apple Property List (bplist00 binary and plist 1.0 XML) formats, with Lean 4 kernel-verified laws via Lynx.",
      package: package(),
      docs: docs(),
      deps: deps(),
      aliases: aliases()
    ]
  end

  def cli do
    [
      preferred_envs: [
        precommit: :test,
        "test.laws": :laws,
        "laws.ide": :laws
      ]
    ]
  end

  def application do
    [extra_applications: [:logger]]
  end

  defp elixirc_paths(:test), do: ["lib", "test/support"]
  defp elixirc_paths(_), do: ["lib"]

  defp deps do
    [
      {:lynx, "~> 0.3.0", only: :laws},
      {:stream_data, "~> 1.1", only: :test},
      {:credo, "~> 1.7", only: [:dev, :test], runtime: false},
      {:dialyxir, "~> 1.4", only: [:dev, :test], runtime: false},
      {:ex_doc, ">= 0.0.0", only: [:dev, :test], runtime: false},
      {:publisho, "~> 1.0", only: :dev, runtime: false}
    ]
  end

  defp aliases do
    [
      precommit: [
        "compile --warnings-as-errors",
        "format --check-formatted",
        "credo --strict",
        "docs --warnings-as-errors",
        "test"
      ],
      "test.laws": [&run_laws/1],
      "laws.ide": [&laws_ide/1]
    ]
  end

  defp package do
    [
      licenses: ["MIT"],
      links: %{"GitHub" => @source_url},
      files: ~w(lib .formatter.exs mix.exs README.md LICENSE.md CHANGELOG.md)
    ]
  end

  defp docs do
    [
      main: "readme",
      extras: ["README.md", "CHANGELOG.md", "LICENSE.md"],
      source_ref: @version,
      source_url: @source_url
    ]
  end

  defp run_laws(args) do
    Mix.Task.run("app.start")
    Application.ensure_all_started(:ex_unit)
    Code.require_file("laws/test_helper.exs")

    files =
      case args do
        [] -> Path.wildcard("laws/*_laws_test.exs") |> Enum.sort()
        paths -> paths
      end

    Enum.each(files, &Code.require_file/1)

    case ExUnit.run() do
      %{failures: 0} -> :ok
      %{failures: n} -> Mix.raise("#{n} Lynx law suite(s) failed")
    end
  end

  defp laws_ide(_args) do
    {_, 0} =
      System.cmd("mix", ["test.laws"],
        env: [{"MIX_ENV", "laws"}, {"LYNX_DEBUG", "olean"}],
        into: IO.stream(:stdio, :line)
      )

    for dir <- ~w[utf16 bytes base64 iso8601 xml_lexer decode_binary decode_xml encode_codec] do
      path = Path.join(["laws", "postlude", dir])
      IO.puts("Building Lake package #{path}...")
      {_, 0} = System.cmd("lake", ["build"], cd: path, into: IO.stream(:stdio, :line))
    end
  end
end
