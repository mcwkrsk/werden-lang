# werden-lang (RU)

WERDEN — экспериментальный языковой проект: смысл как динамический процесс, а не статичная структура.

Статья ORGANISM дооформляется отдельно. Этот репозиторий — спецификация, прототип интерпретатора,
поверхность Workbench и тесты.

Основная (английская) версия README: [README.md](README.md)

## Быстрый запуск

```powershell
$env:PYTHONIOENCODING='utf-8'
py -3 src/werden.py
py -3 src/workbench.py --profile FULL examples/matrix_demo.werden
py -3 tests/test_werden.py
py -3 tests/test_runtime_v2.py
```

Графический Workbench (Tk):

```powershell
py -3 src/workbench_gui.py --profile FULL examples/matrix_demo.werden
py -3 src/workbench_gui.py --gui-smoke --profile REDUCED examples/matrix_demo.werden
```

Локальный SIP-сервер:

```powershell
py -3 src/sip_server.py --token SECRET --state-file sip-state.json
```

## Состав

- `src/` — интерпретатор, текстовая и графическая поверхности, SIP-сервер.
- `toolreg.json` — реестр инструментов и профили ресурсов.
- `grammar.ebnf` — грамматика минимального ядра.
- `examples/` — исполняемые программы на WERDEN.
- `tests/` — тесты формализации и runtime (включая subprocess restart/OCC).
- `docs/` — концепция и формализация (PDF/TeX), каталоги, спецификация поверхности, источники.

## Статус

Исследовательский прототип, не production-релиз. Лицензия — AGPL-3.0 (`LICENSE`).
